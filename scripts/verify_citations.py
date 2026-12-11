#!/usr/bin/env python3
"""Check BibTeX entries for duplicate keys, identifier syntax, and live Crossref/DataCite/arXiv resolution.

  verify_citations.py --offline [FILE.bib ...]   syntax, duplicate keys, DOI/arXiv format, cache check (no network)
  verify_citations.py --live [FILE.bib ...]      live Crossref, DataCite & arXiv verification with [F] / [FAIL] report

Standalone Python 3 standard-library script (zero internal path dependencies).
Results are cached in <root>/registry/citations/<bibkey>.json when cache_dir is used.
The .bib files are never edited. Existence of a reference says nothing about whether
it supports the claim it is cited for.

Note on scope: entries lacking a DOI or arXiv ID report ``no-identifier`` ([NO-ID])
and are not fetched live; therefore ``0 [FAIL]`` means zero broken or mismatched
identifiers, not that every URL-only or manual citation resolved.
"""

from __future__ import annotations

import argparse
import datetime as dt
import difflib
import glob
import json
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DEFAULT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCHEMA = 1
USER_AGENT = "floodproofs-citation-verifier/2.0 (python-urllib)"
TITLE_THRESHOLD = 0.90
ARXIV_BATCH = 50
UPDATE_FLAGS = (
    "retraction", "withdrawal", "removal", "expression_of_concern",
    "correction", "corrigendum", "erratum",
)
DEFAULT_GLOBS = (
    "papers/**/*.bib",
    "docs/**/*.bib",
    "domains/**/*.bib",
)
PAPER_GLOBS = ("papers/**/*.bib",)
DOI_RE = re.compile(r"10\.\d{4,9}/\S+")
ARXIV_ID_RE = re.compile(r"(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?", re.I)


def safe_bibkey(key: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "_", key).strip("_") or "empty"


def format_ts(moment: dt.datetime) -> str:
    return moment.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def discover_bib_files(root, globs=DEFAULT_GLOBS):
    """Return sorted unique existing .bib file paths matching *globs* under *root*."""
    found = set()
    for pattern in globs:
        for path in glob.glob(os.path.join(root, pattern), recursive=True):
            if os.path.isfile(path):
                found.add(os.path.abspath(path))
    return sorted(found)


def parse_bibtex(text):
    """Small brace-aware BibTeX reader: [{'key', 'type', fields...}]."""
    entries, i, n = [], 0, len(text)
    while True:
        match = re.compile(r"@([A-Za-z]+)\s*\{").search(text, i)
        if not match:
            return entries
        etype = match.group(1).lower()
        i = match.end()
        depth, j = 1, i
        while j < n and depth:
            depth += {"{": 1, "}": -1}.get(text[j], 0)
            j += 1
        body, i = text[i:j - 1], j
        if etype in ("comment", "string", "preamble"):
            continue
        key, _, rest = body.partition(",")
        entry = {"key": key.strip(), "type": etype}
        pos = 0
        while True:
            field = re.compile(r"\s*,?\s*([A-Za-z_-]+)\s*=\s*").match(rest, pos)
            if not field:
                break
            pos = field.end()
            if pos < len(rest) and rest[pos] in "{\"":
                quote, depth, k = rest[pos], 0, pos + 1
                while k < len(rest):
                    char = rest[k]
                    if char == "{":
                        depth += 1
                    elif char == "}":
                        if quote == "{" and depth == 0:
                            break
                        depth -= 1
                    elif char == "\"" and quote == "\"" and depth == 0 and rest[k - 1] != "\\":
                        break
                    k += 1
                value, pos = rest[pos + 1:k], k + 1
            else:
                bare = re.compile(r"[^,}\n]*").match(rest, pos)
                value, pos = bare.group(0), bare.end()
            entry[field.group(1).lower()] = " ".join(value.split())
        if entry["key"]:
            entries.append(entry)


def normalise(text):
    text = re.sub(r"<[^>]{0,40}>", " ", text or "")
    text = re.sub(r"\\(?:text[a-z]*|math[a-z]*|emph)\b", " ", text)
    text = re.sub(r"\\['`^\"~=.uvHcdbkr]?\{?([A-Za-z])\}?", r"\1", text)
    text = text.replace("{", "").replace("}", "").replace("$", "")
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c))
    return " ".join(re.sub(r"[^a-z0-9]+", " ", text.lower()).split())


def first_family(authors):
    first = re.split(r"\s+and\s+", authors or "")[0].strip()
    if not first:
        return ""
    if "," in first:
        return normalise(first.split(",")[0])
    if first.startswith("{") and first.endswith("}"):
        return normalise(first)
    words = normalise(first).split()
    return words[-1] if words else ""


def identifier_of(entry):
    doi = entry.get("doi", "").strip()
    doi = re.sub(r"^(?:https?://(?:dx\.)?doi\.org/|doi:\s*)", "", doi, flags=re.I)
    url = entry.get("url", "") + " " + entry.get("howpublished", "")
    if not doi:
        match = re.search(r"doi\.org/(10\.\d{4,9}/[^\s}]+)", url)
        doi = match.group(1) if match else ""
    arxiv_id = r"(\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?"
    match = re.match(r"10\.48550/arxiv\." + arxiv_id, doi, flags=re.I)
    if match:
        return {"type": "arxiv", "value": match.group(1)}
    if doi:
        return {"type": "doi", "value": doi.replace("\\", "")}
    eprint = entry.get("eprint", "")
    match = re.fullmatch(r"(?:arXiv:)?" + arxiv_id, eprint, flags=re.I)
    if not match:
        blob = " ".join((url, entry.get("journal", ""), entry.get("note", ""), eprint))
        match = re.search(r"(?:arxiv\.org/(?:abs|pdf)/|arXiv:\s*)" + arxiv_id, blob, flags=re.I)
    return {"type": "arxiv", "value": match.group(1)} if match else None


def claimed_of(entry):
    year = re.search(r"(?:19|20)\d\d", entry.get("year", "") or entry.get("date", ""))
    return {
        "title": normalise(entry.get("title", "")),
        "first_author": first_family(entry.get("author", "") or entry.get("editor", "")),
        "year": int(year.group(0)) if year else None,
    }


def validate_entry_syntax(entry):
    """Offline syntax & identifier format checks (no network)."""
    notes = []
    claimed = claimed_of(entry)
    if not claimed["title"]:
        notes.append("missing title field")
    if entry.get("doi"):
        raw_doi = re.sub(r"^(?:https?://(?:dx\.)?doi\.org/|doi:\s*)", "",
                         entry["doi"].strip(), flags=re.I).replace("\\", "")
        if not DOI_RE.fullmatch(raw_doi):
            notes.append("malformed DOI: %r" % entry["doi"])
    ident = identifier_of(entry)
    if ident and ident["type"] == "doi" and not DOI_RE.fullmatch(ident["value"]):
        notes.append("malformed DOI: %r" % ident["value"])
    if ident and ident["type"] == "arxiv" and not ARXIV_ID_RE.fullmatch(ident["value"]):
        notes.append("malformed arXiv ID: %r" % ident["value"])
    return notes


def http_fetch(url):
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return response.status, response.read(4 * 1024 * 1024)
    except urllib.error.HTTPError as exc:
        return exc.code, b""
    except (urllib.error.URLError, OSError, ValueError):
        return 0, b""


class TransportError(Exception):
    pass


def _get(fetch, url):
    status, body = fetch(url)
    if status == 200:
        return body
    if status == 404:
        return None
    raise TransportError("HTTP %s from %s" % (status or "no response",
                                              urllib.parse.urlsplit(url).netloc))


def resolve_doi(fetch, doi):
    if not DOI_RE.fullmatch(doi):
        return None
    quoted = urllib.parse.quote(doi, safe="/()")
    body = _get(fetch, "https://api.crossref.org/works/" + quoted)
    if body is not None:
        message = json.loads(body)["message"]
        title = (message.get("title") or [""])[0]
        titles = [title]
        if message.get("subtitle"):
            titles.append(title + " " + message["subtitle"][0])
        authors = message.get("author") or []
        first_personal = next(
            (a["family"] for a in authors
             if a.get("family") and a.get("sequence", "first") == "first"),
            None,
        )
        first_author = first_personal or (
            (authors[0].get("family") or authors[0].get("name", "")) if authors else ""
        )
        years = sorted({
            message[k]["date-parts"][0][0]
            for k in ("issued", "published-print", "published-online", "published")
            if (message.get(k) or {}).get("date-parts", [[None]])[0][0]
        })
        flags = []
        for update in message.get("updated-by") or []:
            kind = str(update.get("type", "")).lower().replace("-", "_")
            if kind in UPDATE_FLAGS:
                flags.append({"type": kind, "detail": "see DOI %s" % update.get("DOI", "?")})
        return {
            "source": "crossref", "titles": titles, "years": years,
            "flags": flags, "first_author": first_author,
        }
    body = _get(fetch, "https://api.datacite.org/dois/" + quoted)
    if body is None:
        return None
    attributes = json.loads(body)["data"]["attributes"]
    creators = attributes.get("creators") or []
    author = ""
    if creators:
        author = creators[0].get("familyName") or creators[0].get("name", "").split(",")[0]
    year = attributes.get("publicationYear")
    return {
        "source": "datacite",
        "titles": [t.get("title", "") for t in attributes.get("titles", [])],
        "years": [int(year)] if year else [],
        "first_author": author,
        "flags": [],
    }


def resolve_arxiv(fetch, ids, delay=3.0):
    ns = {"a": "http://www.w3.org/2005/Atom"}
    out = {}
    for start in range(0, len(ids), ARXIV_BATCH):
        if start:
            time.sleep(delay)
        batch = ids[start:start + ARXIV_BATCH]
        url = "https://export.arxiv.org/api/query?max_results=%d&id_list=%s" % (
            len(batch), urllib.parse.quote(",".join(batch), safe=",/"))
        body = _get(fetch, url)
        if body is None:
            continue
        for entry in ET.fromstring(body).findall("a:entry", ns):
            raw_id = entry.findtext("a:id", "", ns)
            match = re.search(r"/abs/(.+?)(?:v\d+)?$", raw_id)
            title = " ".join(entry.findtext("a:title", "", ns).split())
            if not match or title == "Error":
                continue
            name = entry.findtext("a:author/a:name", "", ns)
            published = entry.findtext("a:published", "", ns)[:4]
            updated = entry.findtext("a:updated", "", ns)[:4]
            out[match.group(1)] = {
                "source": "arxiv", "titles": [title], "flags": [],
                "years": sorted({int(y) for y in (published, updated) if y.isdigit()}),
                "first_author": name.split()[-1] if name.split() else "",
            }
    return out


def judge(claimed, found):
    if found is None:
        return "unresolved", ["identifier did not resolve"], 0.0
    similarity = max((difflib.SequenceMatcher(None, claimed["title"], normalise(t),
                                              autojunk=False).ratio()
                      for t in found["titles"]), default=0.0)
    mismatches = []
    if not claimed["title"]:
        mismatches.append("entry has no title")
    elif similarity < TITLE_THRESHOLD:
        mismatches.append("title similarity %.2f is below %.2f (found: %s)"
                          % (similarity, TITLE_THRESHOLD, (found["titles"] or ["?"])[0][:120]))
    theirs = normalise(found["first_author"])
    ours = claimed["first_author"]
    if ours and theirs and not (ours == theirs or set(ours.split()) & set(theirs.split())):
        mismatches.append("first author %r, source has %r" % (ours, theirs))
    if claimed["year"] and found["years"] and min(abs(claimed["year"] - y) for y in found["years"]) > 1:
        mismatches.append("year %d, source has %s" % (claimed["year"], found["years"]))
    return ("mismatch" if mismatches else "verified"), mismatches, round(similarity, 3)


def cache_path(cache_dir, key):
    return os.path.join(cache_dir, safe_bibkey(key) + ".json")


def read_cache(cache_dir, key):
    if not cache_dir:
        return None
    try:
        with open(cache_path(cache_dir, key), "rb") as handle:
            return json.loads(handle.read().decode("utf-8"))
    except (OSError, ValueError):
        return None


def cache_matches(record, entry):
    return (record is not None and record.get("bibkey") == entry["key"]
            and record.get("claimed") == claimed_of(entry)
            and record.get("identifier") == identifier_of(entry))


def verify(bib_files, cache_dir, root, offline=False, refresh=False, fetch=http_fetch,
           delay=0.25, now=None, keys=None, require_cache=False):
    """Returns (rows, problems). rows: (bibkey, file, verdict, notes)."""
    now = now or dt.datetime.now(dt.timezone.utc)
    entries = []
    file_dups = set()
    for path in bib_files:
        with open(path, "r", encoding="utf-8", errors="replace") as handle:
            rel = os.path.relpath(path, root).replace(os.sep, "/")
            seen_in_file = set()
            for entry in parse_bibtex(handle.read()):
                if keys and entry["key"] not in keys:
                    continue
                if entry["key"] in seen_in_file:
                    file_dups.add((rel, entry["key"]))
                seen_in_file.add(entry["key"])
                entries.append((rel, entry))

    seen, conflicts = {}, set()
    for rel, entry in entries:
        print_of = (identifier_of(entry), claimed_of(entry)["title"])
        if seen.setdefault(safe_bibkey(entry["key"]), print_of) != print_of:
            conflicts.add(safe_bibkey(entry["key"]))

    todo = {}
    for rel, entry in entries:
        key = entry["key"]
        if key not in todo and (refresh or not cache_matches(read_cache(cache_dir, key), entry)):
            todo[key] = entry
    errors = {}
    if not offline and todo:
        if cache_dir:
            os.makedirs(cache_dir, exist_ok=True)
        arxiv_ids = sorted({
            identifier_of(e)["value"] for e in todo.values()
            if (identifier_of(e) or {}).get("type") == "arxiv"
        })
        arxiv, arxiv_error = {}, None
        if arxiv_ids:
            try:
                arxiv = resolve_arxiv(fetch, arxiv_ids)
            except (TransportError, ValueError, ET.ParseError) as exc:
                arxiv_error = str(exc)
        live_records = {}
        for key, entry in sorted(todo.items()):
            identifier, claimed, found = identifier_of(entry), claimed_of(entry), None
            try:
                if identifier is None:
                    verdict, mismatches, similarity = "no-identifier", [], 0.0
                else:
                    if identifier["type"] == "doi":
                        found = resolve_doi(fetch, identifier["value"])
                        time.sleep(delay)
                    elif arxiv_error:
                        raise TransportError(arxiv_error)
                    else:
                        found = arxiv.get(identifier["value"])
                    verdict, mismatches, similarity = judge(claimed, found)
            except (TransportError, ValueError, KeyError, IndexError) as exc:
                errors[key] = "lookup failed, not cached: %s" % exc
                continue
            record = {
                "schema": SCHEMA, "bibkey": key, "checked": format_ts(now),
                "identifier": identifier, "claimed": claimed,
                "found": None if found is None else {
                    "source": found["source"], "title": (found["titles"] or [""])[0],
                    "first_author": found["first_author"], "years": found["years"],
                },
                "verdict": verdict, "mismatches": mismatches,
                "flags": [] if found is None else found["flags"],
                "bib_files": sorted({r for r, e in entries if e["key"] == key}),
                "title_similarity": similarity,
            }
            live_records[key] = record
            if cache_dir:
                with open(cache_path(cache_dir, key), "w", encoding="utf-8", newline="\n") as handle:
                    handle.write(json.dumps(record, indent=2, ensure_ascii=False) + "\n")
    else:
        live_records = {}

    rows, problems = [], 0
    for rel, entry in entries:
        key = entry["key"]
        record = live_records.get(key) or read_cache(cache_dir, key)
        syntax_notes = validate_entry_syntax(entry)
        if (rel, key) in file_dups:
            verdict, notes = "duplicate", ["duplicate BibTeX key in %s" % rel]
        elif safe_bibkey(key) in conflicts:
            verdict, notes = "mismatch", ["this key names different works in different .bib files"]
        elif key in errors:
            verdict, notes = "error", [errors[key]]
        elif syntax_notes and offline:
            verdict, notes = "syntax-error", syntax_notes
        elif cache_matches(record, entry):
            verdict = record["verdict"]
            notes = list(record["mismatches"]) + [
                "%s: %s" % (f["type"].upper(), f["detail"]) for f in record["flags"]
            ]
        elif offline and not require_cache:
            verdict, notes = "offline-ok", []
        else:
            verdict, notes = "not-cached", ["no cached result for this entry as written"]
        retracted = record is not None and any(
            f["type"] in ("retraction", "withdrawal", "removal") for f in record.get("flags", [])
        )
        if verdict not in ("verified", "no-identifier", "offline-ok") or retracted:
            problems += 1
        rows.append((key, rel, verdict, notes))
    return rows, problems


def _badge(verdict: str) -> str:
    if verdict == "verified":
        return "[F]"
    if verdict == "offline-ok":
        return "[OFFLINE-OK]"
    if verdict == "no-identifier":
        return "[NO-ID]"
    return "[FAIL]"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("bib", nargs="*", help="default: papers, docs and domains bibliographies")
    parser.add_argument("--root", default=DEFAULT_ROOT)
    parser.add_argument("--cache-dir", help="default: <root>/registry/citations")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true",
                      help="syntax, duplicate-key, DOI/arXiv format, and cache check only (no network)")
    mode.add_argument("--live", action="store_true",
                      help="query Crossref, DataCite, and arXiv live and emit [F] / [FAIL] report")
    parser.add_argument("--require-cache", action="store_true",
                        help="in --offline mode, fail entries that lack a cached live receipt")
    parser.add_argument("--refresh", action="store_true", help="re-query cached entries")
    parser.add_argument("--keys", help="comma-separated bib keys")
    parser.add_argument("--papers-only", action="store_true", help="scan only papers/**/*.bib")
    parser.add_argument("--allow-empty", action="store_true",
                        help="exit 0 cleanly when no .bib files are found")
    args = parser.parse_args(argv)

    files = args.bib or discover_bib_files(args.root, PAPER_GLOBS if args.papers_only else DEFAULT_GLOBS)
    if not files:
        if args.allow_empty:
            print("OK: 0 .bib files found (skipped)")
            return 0
        parser.error("no .bib files")
    cache_dir = args.cache_dir or os.path.join(args.root, "registry", "citations")
    offline = args.offline and not args.live
    try:
        rows, problems = verify(
            files, cache_dir, args.root, offline=offline, refresh=args.refresh,
            keys=set(args.keys.split(",")) if args.keys else None,
            require_cache=args.require_cache,
        )
    except OSError as exc:
        print("ERROR %s" % exc, file=sys.stderr)
        return 2
    counts = {}
    for key, rel, verdict, notes in rows:
        counts[verdict] = counts.get(verdict, 0) + 1
        badge = _badge(verdict)
        if args.live or verdict not in ("verified", "offline-ok") or notes:
            print("%-12s %-13s %s (%s)%s" % (
                badge, verdict, key, rel, "".join("\n    " + n for n in notes)))
    print("%d entries: %s" % (len(rows), ", ".join("%s=%d" % kv for kv in sorted(counts.items()))))
    if counts.get("no-identifier", 0):
        print("NOTE: %d entry/entries had no DOI or arXiv ID (reported as no-identifier and not fetched live)." % counts["no-identifier"])
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
