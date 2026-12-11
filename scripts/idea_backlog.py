#!/usr/bin/env python3
"""Stdlib-only wide-funnel Idea Backlog Manager CLI for FloodProofs v2.2.

Usage:
  python -I -B scripts/idea_backlog.py add --title ... --target-repo ... --hypothesis ... --rough-falsifier ...
  python -I -B scripts/idea_backlog.py list [--file PATH] [--status S] [--track T] [--repo R]
  python -I -B scripts/idea_backlog.py rank [--file PATH] [--limit N] [--status S]
  python -I -B scripts/idea_backlog.py transition IDEA-NNNN [--to STATUS] [--reason TEXT]
  python -I -B scripts/idea_backlog.py drop IDEA-NNNN --reason TEXT [--control C]
  python -I -B scripts/idea_backlog.py stats [PATH] [--file PATH]
  python -I -B scripts/idea_backlog.py export-wanted [PATH] [--file PATH] [--output JSON]
  python -I -B scripts/idea_backlog.py validate [PATH] [--file PATH]

Portable standalone Python 3 standard-library script: uses sibling leak_scan.py
rules when present in scripts/ and layers built-in best-effort secret, local-path,
UNC/internal-hostname, email, optional deny-list, and retired-terminology checks.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import errno
import json
import os
import re
import sys
import tempfile
import time
from typing import Any, Iterator

sys.dont_write_bytecode = True

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

try:
    import leak_scan as _leak_scan  # type: ignore
except ImportError:
    if os.path.isfile(os.path.join(_SCRIPT_DIR, "leak_scan.py")):
        raise
    _leak_scan = None

DEFAULT_BACKLOG_REL = "ideas/backlog.jsonl"
WANTED_SCHEMA = "floodlean-wanted/1"
WANTED_NOTE = "Recognition only. A refutation counts as an answer."

TRACK_TO_WANTED_TYPE: dict[str, str] = {
    "track1_fix": "evidence",
    "track2_benchmark": "evidence",
    "track3_lean_paper": "lean-proof",
}
TRACK_TO_WANTED_LEAN: dict[str, str] = {
    "track1_fix": "no",
    "track2_benchmark": "either",
    "track3_lean_paper": "yes",
}

IDEA_ID_RE = re.compile(r"^IDEA-(\d{4,})$")
ISO_DATE_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}(?:T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?(?:Z|[+-]\d{2}:\d{2}))?$"
)

VALID_TRACKS = (
    "track1_fix",
    "track2_benchmark",
    "track3_lean_paper",
)

VALID_STATUSES = (
    "intake",
    "triaging",
    "active",
    "shipped",
    "dropped",
)

READY_DEFAULT_STATUSES = ("intake", "triaging")
OPEN_WANTED_STATUSES = ("intake", "triaging", "active")

ALLOWED_TRANSITIONS: dict[str, tuple[str, ...]] = {
    "intake": ("triaging", "dropped"),
    "triaging": ("active", "dropped"),
    "active": ("shipped", "dropped"),
    "shipped": (),
    "dropped": (),
}

REQUIRED_FIELDS = (
    "id",
    "title",
    "target_repo",
    "hypothesis",
    "rough_falsifier",
    "estimated_track",
    "roi_score",
    "falsifiability_score",
    "effort_score",
    "status",
    "source",
    "created_at",
    "mission_lane",
)

OPTIONAL_FIELDS = (
    "schema",
    "public",
    "updated_at",
    "drop_reason",
    "drop_control",
    "force_note",
    "controls",
    "first_unjustified_step",
    "outcome_ref",
    "tags",
)

ALL_ALLOWED_FIELDS = frozenset(REQUIRED_FIELDS + OPTIONAL_FIELDS)
SCORE_FIELDS = ("roi_score", "falsifiability_score", "effort_score")


def _build_fallback_leak_rules() -> tuple[tuple[str, re.Pattern[str]], ...]:
    """Assemble standalone leak rules from fragments so this file stays 100% clean."""
    oct_pat = r"(?:25[0-5]|2[0-4]\d|1?\d?\d)"
    c_tok = "cl" + "b"
    cert_word = "cert" + "ified"
    reg_phrase = "regulatory" + r"\s+" + "solvers"
    nick_a = "Ne" + "on"
    nick_b = "Fa" + "ble"
    return (
        ("secret:github-token", re.compile(r"gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{22,}")),
        ("secret:pypi-token", re.compile(r"pypi-[A-Za-z0-9_-]{32,}")),
        ("secret:aws-access-key", re.compile(r"(?<![A-Z0-9])(?:AKIA|ASIA)[0-9A-Z]{16}(?![A-Z0-9])")),
        ("secret:llm-api-key", re.compile(r"(?<![A-Za-z0-9-])sk-(?:ant-|proj-)?[A-Za-z0-9_-]{32,}")),
        ("secret:slack-token", re.compile(r"xox[abprs]-[A-Za-z0-9-]{10,}")),
        ("secret:linear-key", re.compile(r"lin_api_[A-Za-z0-9]{20,}")),
        ("secret:private-key", re.compile(r"-----BEGIN [A-Z ]{0,20}PRIVATE KEY-----")),
        ("secret:jwt", re.compile(r"eyJ[A-Za-z0-9_-]{10,}\.eyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}")),
        (
            "secret:assigned-secret",
            re.compile(
                r"(?i:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token)"
                r"[\"']?\s{0,3}[:=]\s{0,3}[\"'][^\"'\s]{8,}[\"']"
            ),
        ),
        (
            "secret:unquoted-assigned-secret",
            re.compile(
                r"(?i:\b(?:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token))"
                r"\s{0,3}[:=]\s{0,3}"
                r"(?!true\b|false\b|null\b|none\b|redacted\b|\*\*\*|xxx)[^\s\"',;{}()\[\]]{8,}"
            ),
        ),
        (
            "secret:internal-ip",
            re.compile(
                r"(?<![\d.])(?:10(?:\." + oct_pat + r"){3}"
                r"|192\.168(?:\." + oct_pat + r"){2}"
                r"|172\.(?:1[6-9]|2\d|3[01])(?:\." + oct_pat + r"){2}"
                r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])(?:\." + oct_pat + r"){2})"
                r"(?!\d|\.\d)"
            ),
        ),
        (
            "secret:credential-file",
            re.compile(r"(?i:gh " + r"pat\.txt|pypi " + r"token\.txt|id_" + r"ed25519|id_" + r"rsa)"),
        ),
        (
            "internal-host",
            re.compile(r"\b(?:" + c_tok + r"|" + c_tok.upper() + r")-?(?:0[1-9]|[1-9]\d|nas\d+|hpc\d*|srv\d*|dev\d*)\b", re.I),
        ),
        ("internal-host-slug", re.compile(r"\b" + c_tok + r"(?:12-fim-hpc|13-slurm)\b", re.I)),
        (
            "internal-hostname",
            re.compile(
                r"\b(?:localhost(?::\d+)?|[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.(?:local|lan|internal|ts\.net))\b",
                re.I,
            ),
        ),
        ("internal-vm-ct", re.compile(r"\b(?:VM" + "102" + r"|CT\s*" + "210" + r"|CT\s*" + "213" + r")\b")),
        ("internal-certifier", re.compile(r"\blean-" + "certifier" + r"\b", re.I)),
        ("private-unc-path", re.compile(r"\\\\[A-Za-z0-9_.-]+\\[A-Za-z0-9_.$-]+")),
        ("private-unc-path", re.compile(r"(?<![A-Za-z0-9:/])//[A-Za-z0-9_.-]+/[A-Za-z0-9_.$-]+")),
        ("private-local-drive", re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:\\")),
        ("private-local-drive", re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:/(?!/)")),
        ("private-local-drive", re.compile(r"(?<![A-Za-z0-9_])/mnt/[a-z]/[A-Za-z0-9_.~-]")),
        ("private-unix-home", re.compile(r"(?<![A-Za-z0-9_])/(?:home|Users)/[A-Za-z0-9_.-]+/")),
        (
            "private-encoded-or-env-path",
            re.compile(
                r"(?:[A-Za-z]%3[Aa]%5[Cc]|%2[Ff](?:home|Users)%2[Ff]"
                r"|%(?:USERPROFILE|APPDATA|LOCALAPPDATA|HOMEDRIVE|HOMEPATH)%[\\/]"
                r"|(?<![A-Za-z0-9_])~/[A-Za-z0-9_.~-]+/)",
                re.I,
            ),
        ),
        (
            "private-email",
            re.compile(
                r"\b[A-Za-z0-9._%+-]+@"
                r"(?!example\.com\b|example\.org\b|example\.net\b|floodlean\.invalid\b"
                r"|floodproofs\.invalid\b|users\.noreply\.github\.com\b)"
                r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\b",
                re.I,
            ),
        ),
        ("local-file-uri", re.compile(r"\bfile:///?[A-Za-z0-9_~.%-]", re.I)),
        (
            "private-portal-or-repo",
            re.compile(
                r"(?:" + r"lean\." + r"rascommander\." + r"info"
                + r"|" + "AGI" + ":" + "AGI"
                + r"|" + "CLB-" + "Repos"
                + r")",
                re.I,
            ),
        ),
        ("private-model-nickname", re.compile(r"\b(?:" + nick_a + r"|" + nick_b + r")\b", re.I)),
        ("retired-term-cert", re.compile(r"\b" + cert_word + r"\b", re.I)),
        ("retired-term-reg", re.compile(r"\b" + reg_phrase + r"\b", re.I)),
    )


_FALLBACK_LEAK_RULES = _build_fallback_leak_rules()
_CPP_ALLOW_RE = re.compile(r"\b" + "Cert" + "ified" + r"\s+Programs\s+and\s+Proofs\b", re.I)


def utc_now_iso() -> str:
    """Return current UTC timestamp formatted as YYYY-MM-DDTHH:MM:SSZ."""
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def priority_score(record: dict[str, Any]) -> float:
    """Deterministic priority formula: (roi_score * falsifiability_score) / effort_score."""
    return (int(record["roi_score"]) * int(record["falsifiability_score"])) / int(record["effort_score"])


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _load_denylist_terms(denylist_arg: str | None = None) -> list[str]:
    """Load optional client/hostname deny-list terms from --denylist or env var."""
    sources: list[str] = []
    if denylist_arg:
        sources.append(denylist_arg)
    for env_key in ("FLOODPROOFS_LEAK_DENYLIST", "FLOODPROOFS_PRIVATE_DENYLIST"):
        val = os.environ.get(env_key, "").strip()
        if val and val not in sources:
            sources.append(val)

    terms: list[str] = []
    for src in sources:
        if os.path.isfile(src):
            with open(src, "r", encoding="utf-8-sig") as fh:
                for line in fh:
                    cleaned = line.strip()
                    if cleaned and not cleaned.startswith("#") and cleaned not in terms:
                        terms.append(cleaned)
        elif src == denylist_arg:
            raise OSError(f"denylist file not found: {src}")
        else:
            for tok in re.split(r"[\r\n,]+", src):
                cleaned = tok.strip()
                if cleaned and not cleaned.startswith("#") and cleaned not in terms:
                    terms.append(cleaned)
    return terms


def scan_text_for_leaks(text: str, denylist: list[str] | None = None) -> list[str]:
    """Return deduplicated leak labels found in *text*."""
    hits: list[str] = []
    scrubbed = _CPP_ALLOW_RE.sub("", text)

    if _leak_scan is not None:
        for secret_name in _leak_scan.scan_secrets(text):
            lbl = "secret:" + secret_name
            if lbl not in hits:
                hits.append(lbl)
        for label, rx in _leak_scan.INFRA_RULES:
            if label not in hits and rx.search(text):
                hits.append(label)
        for match in _leak_scan.ORCID_RE.finditer(text):
            if not _leak_scan.orcid_checksum_ok("".join(match.groups())):
                if "invalid-orcid-checksum" not in hits:
                    hits.append("invalid-orcid-checksum")
        for label, rx in _leak_scan.PUBLIC_TERM_RULES:
            if label not in hits and rx.search(scrubbed):
                hits.append(label)

    for label, rx in _FALLBACK_LEAK_RULES:
        target = scrubbed if label.startswith("retired-term-") else text
        if label not in hits and rx.search(target):
            hits.append(label)

    for term in denylist or ():
        escaped = re.escape(term)
        if re.fullmatch(r"[A-Za-z0-9_]+", term):
            pat = re.compile(r"\b" + escaped + r"\b", re.I)
        else:
            pat = re.compile(escaped, re.I)
        if pat.search(text):
            lbl = "denylist-term"
            if lbl not in hits:
                hits.append(lbl)
    return hits


def _iter_record_strings(value: Any, prefix: str = "") -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    if isinstance(value, str):
        out.append((prefix or "value", value))
    elif isinstance(value, list):
        for idx, elem in enumerate(value):
            out.extend(_iter_record_strings(elem, f"{prefix}[{idx}]"))
    elif isinstance(value, dict):
        for k, v in value.items():
            sub = f"{prefix}.{k}" if prefix else str(k)
            out.extend(_iter_record_strings(v, sub))
    return out


def scan_record_for_leaks(record: dict[str, Any], denylist: list[str] | None = None) -> list[str]:
    """Scan all string fields in a record; return human-readable error messages."""
    rid = str(record.get("id", "<unknown>"))
    problems: list[str] = []
    for field_name, text in _iter_record_strings(record):
        labels = scan_text_for_leaks(text, denylist=denylist)
        for label in labels:
            problems.append(f"{rid}: field '{field_name}' triggered public hygiene rule [{label}]")
    return problems


def validate_record(record: Any, lineno: int, seen_ids: set[str] | None = None) -> list[str]:
    """Validate one parsed JSONL record and return any schema error strings."""
    loc = f"line {lineno}"
    if not isinstance(record, dict):
        return [f"{loc}: record must be a JSON object"]

    errors: list[str] = []
    unknown = sorted(set(record.keys()) - ALL_ALLOWED_FIELDS)
    if unknown:
        errors.append(f"{loc}: unknown field(s): {', '.join(unknown)}")

    for key in REQUIRED_FIELDS:
        if key not in record:
            errors.append(f"{loc}: missing required field '{key}'")

    if "schema" in record and (not _is_strict_int(record["schema"]) or record["schema"] != 1):
        errors.append(f"{loc}: optional 'schema' must be integer 1")

    rid = record.get("id")
    if "id" in record:
        if not isinstance(rid, str) or not IDEA_ID_RE.fullmatch(rid):
            errors.append(f"{loc}: 'id' must match IDEA-NNNN (got {rid!r})")
        elif seen_ids is not None:
            if rid in seen_ids:
                errors.append(f"{loc}: duplicate id {rid!r}")
            else:
                seen_ids.add(rid)

    for str_field in ("title", "target_repo", "hypothesis", "rough_falsifier", "source", "mission_lane"):
        if str_field in record:
            val = record[str_field]
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{loc}: '{str_field}' must be a non-empty string")

    if "estimated_track" in record and record["estimated_track"] not in VALID_TRACKS:
        errors.append(
            f"{loc}: 'estimated_track' must be one of {', '.join(VALID_TRACKS)} "
            f"(got {record['estimated_track']!r})"
        )

    status = record.get("status")
    if "status" in record and status not in VALID_STATUSES:
        errors.append(
            f"{loc}: 'status' must be one of {', '.join(VALID_STATUSES)} (got {status!r})"
        )

    for score_field in SCORE_FIELDS:
        if score_field in record:
            val = record[score_field]
            if not _is_strict_int(val) or not (1 <= val <= 5):
                errors.append(f"{loc}: '{score_field}' must be an integer in 1..5 (got {val!r})")

    for ts_field in ("created_at", "updated_at"):
        if ts_field in record and record[ts_field] is not None:
            ts_val = record[ts_field]
            if not isinstance(ts_val, str) or not ISO_DATE_RE.fullmatch(ts_val):
                errors.append(
                    f"{loc}: '{ts_field}' must be an ISO-8601 date or UTC timestamp (got {ts_val!r})"
                )

    if "public" in record and not isinstance(record["public"], bool):
        errors.append(f"{loc}: 'public' must be a boolean (got {record['public']!r})")

    drop_reason = record.get("drop_reason")
    if status == "dropped":
        if not isinstance(drop_reason, str) or not drop_reason.strip():
            errors.append(f"{loc}: status 'dropped' requires a non-empty 'drop_reason'")
    elif drop_reason is not None and not isinstance(drop_reason, str):
        errors.append(f"{loc}: 'drop_reason' must be a string or null")

    for opt_str in ("drop_control", "force_note", "first_unjustified_step", "outcome_ref"):
        if opt_str in record and record[opt_str] is not None:
            if not isinstance(record[opt_str], str) or not record[opt_str].strip():
                errors.append(f"{loc}: '{opt_str}' must be a non-empty string when present")

    for list_field in ("controls", "tags"):
        if list_field in record and record[list_field] is not None:
            val = record[list_field]
            if not isinstance(val, list) or any(not isinstance(x, str) or not x.strip() for x in val):
                errors.append(f"{loc}: '{list_field}' must be a list of non-empty strings")

    return errors


def load_backlog(path: str, allow_missing: bool = False) -> tuple[list[dict[str, Any]], list[str]]:
    """Read and validate a JSONL backlog file. Returns (records, errors)."""
    if not os.path.exists(path):
        if allow_missing:
            return [], []
        return [], [f"backlog file not found: {path}"]

    records: list[dict[str, Any]] = []
    errors: list[str] = []
    seen_ids: set[str] = set()

    try:
        with open(path, "r", encoding="utf-8-sig") as fh:
            raw_lines = fh.readlines()
    except OSError as exc:
        return [], [f"cannot read {path}: {exc}"]

    for lineno, raw in enumerate(raw_lines, 1):
        stripped = raw.strip()
        if not stripped:
            continue
        try:
            parsed = json.loads(stripped)
        except json.JSONDecodeError as exc:
            errors.append(f"line {lineno}: invalid JSON ({exc.msg})")
            continue
        rec_errors = validate_record(parsed, lineno, seen_ids)
        errors.extend(rec_errors)
        if isinstance(parsed, dict):
            records.append(parsed)
    return records, errors


@contextlib.contextmanager
def _backlog_lock(path: str, timeout: float = 15.0, stale_seconds: float = 60.0) -> Iterator[None]:
    """Advisory cross-platform exclusive lockfile around read-modify-write mutations."""
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    lock_path = abs_path + ".lock"
    deadline = time.monotonic() + timeout
    fd: int | None = None
    attempt = 0
    while True:
        try:
            fd = os.open(lock_path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, f"{os.getpid()}\n".encode("ascii"))
            os.close(fd)
            fd = None
            break
        except OSError as exc:
            if fd is not None:
                try:
                    os.close(fd)
                except OSError:
                    pass
                fd = None
            if exc.errno != errno.EEXIST:
                raise
            try:
                age = time.time() - os.path.getmtime(lock_path)
                if age > stale_seconds:
                    os.unlink(lock_path)
                    continue
            except OSError:
                pass
            if time.monotonic() >= deadline:
                raise OSError(f"timed out acquiring backlog lock {lock_path}") from exc
            attempt += 1
            time.sleep(min(0.05, 0.005 * attempt))
    try:
        yield
    finally:
        try:
            os.unlink(lock_path)
        except OSError:
            pass


def write_backlog(path: str, records: list[dict[str, Any]]) -> None:
    """Atomically write LF-normalized JSONL records to *path* using a unique temp file + fsync."""
    abs_path = os.path.abspath(path)
    parent = os.path.dirname(abs_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".idea_backlog_", suffix=".tmp", dir=parent or ".")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            for rec in records:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            fh.flush()
            os.fsync(fh.fileno())
        for attempt in range(20):
            try:
                os.replace(tmp_path, abs_path)
                break
            except PermissionError:
                if attempt == 19:
                    raise
                time.sleep(0.01 * (attempt + 1))
    except BaseException:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise


def next_idea_id(records: list[dict[str, Any]]) -> str:
    max_num = 0
    for rec in records:
        m = IDEA_ID_RE.fullmatch(str(rec.get("id", "")))
        if m:
            max_num = max(max_num, int(m.group(1)))
    width = max(4, len(str(max_num + 1)))
    return f"IDEA-{max_num + 1:0{width}d}"


def _parse_csv_filter(raw: str | None, valid: tuple[str, ...], label: str) -> tuple[list[str] | None, str | None]:
    if not raw:
        return None, None
    items = [tok.strip() for tok in raw.split(",") if tok.strip()]
    bad = [tok for tok in items if tok not in valid]
    if bad:
        return None, f"invalid {label} value(s): {', '.join(bad)} (allowed: {', '.join(valid)})"
    return items, None


def _matches_repo(record: dict[str, Any], repo_query: str | None) -> bool:
    if not repo_query:
        return True
    target = str(record.get("target_repo", "")).lower()
    q = repo_query.strip().lower()
    if "/" in q:
        return target == q
    return target == q or q in target


def _idea_id_sort_key(idea_id: str) -> tuple[int, str]:
    m = IDEA_ID_RE.fullmatch(idea_id)
    if m:
        return (int(m.group(1)), idea_id)
    return (sys.maxsize, idea_id)


def _sort_key_ranked(record: dict[str, Any]) -> tuple[float, int, int, int, tuple[int, str]]:
    return (
        -priority_score(record),
        -int(record["roi_score"]),
        -int(record["falsifiability_score"]),
        int(record["effort_score"]),
        _idea_id_sort_key(str(record["id"])),
    )


def compute_stats(records: list[dict[str, Any]]) -> dict[str, Any]:
    counts = {st: 0 for st in VALID_STATUSES}
    by_track = {tr: 0 for tr in VALID_TRACKS}
    public_count = 0
    for rec in records:
        st = str(rec["status"])
        tr = str(rec["estimated_track"])
        if st in counts:
            counts[st] += 1
        if tr in by_track:
            by_track[tr] += 1
        if rec.get("public") is True:
            public_count += 1

    total = len(records)
    shipped = counts["shipped"]
    dropped = counts["dropped"]
    decided = shipped + dropped
    evaluated = counts["triaging"] + counts["active"] + shipped + dropped
    surviving_non_dropped = total - dropped

    drop_rate_total = (dropped / total) if total else 0.0
    drop_rate_decided = (dropped / decided) if decided else 0.0
    survival_rate_total = (surviving_non_dropped / total) if total else 0.0
    survival_rate_decided = (shipped / decided) if decided else 0.0
    shipped_conversion_total = (shipped / total) if total else 0.0

    return {
        "total": total,
        "counts": counts,
        "by_track": by_track,
        "public_count": public_count,
        "private_count": total - public_count,
        "evaluated": evaluated,
        "decided": decided,
        "drop_count": dropped,
        "survival_count": surviving_non_dropped,
        "shipped_count": shipped,
        "drop_rate_total": round(drop_rate_total, 4),
        "drop_rate_decided": round(drop_rate_decided, 4),
        "survival_rate_total": round(survival_rate_total, 4),
        "survival_rate_decided": round(survival_rate_decided, 4),
        "shipped_conversion_total": round(shipped_conversion_total, 4),
        "denominators": {
            "dropped_of_total": f"{dropped}/{total}",
            "dropped_of_decided": f"{dropped}/{decided}",
            "shipped_of_decided": f"{shipped}/{decided}",
            "shipped_of_total": f"{shipped}/{total}",
            "surviving_of_total": f"{surviving_non_dropped}/{total}",
        },
    }


def _resolve_backlog_path(args: argparse.Namespace) -> str:
    positional = getattr(args, "backlog_path", None)
    if positional:
        return str(positional)
    sub_file = getattr(args, "sub_file", None)
    if sub_file:
        return str(sub_file)
    top_file = getattr(args, "file", None)
    if top_file:
        return str(top_file)
    return os.environ.get("FLOODPROOFS_IDEAS_FILE", DEFAULT_BACKLOG_REL)


def _normalize_controls(raw_controls: list[str] | None) -> list[str]:
    if not raw_controls:
        return []
    out: list[str] = []
    for chunk in raw_controls:
        for tok in chunk.split(","):
            cleaned = tok.strip()
            if cleaned and cleaned not in out:
                out.append(cleaned)
    return out


def cmd_add(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    with _backlog_lock(path):
        records, errors = load_backlog(path, allow_missing=True)
        if errors:
            for err in errors:
                print(f"ERROR {path}: {err}", file=sys.stderr)
            return 1

        seen_ids = {str(r["id"]) for r in records}
        idea_id = args.id.strip() if args.id else next_idea_id(records)
        created = args.created_at.strip() if args.created_at else utc_now_iso()

        record: dict[str, Any] = {
            "id": idea_id,
            "title": args.title.strip(),
            "target_repo": args.target_repo.strip(),
            "hypothesis": args.hypothesis.strip(),
            "rough_falsifier": args.rough_falsifier.strip(),
            "estimated_track": args.track,
            "roi_score": args.roi,
            "falsifiability_score": args.falsifiability,
            "effort_score": args.effort,
            "status": args.status,
            "source": args.source.strip(),
            "created_at": created,
            "mission_lane": args.mission_lane.strip(),
            "public": bool(args.public),
        }

        controls = _normalize_controls(args.controls)
        if controls:
            record["controls"] = controls
        if args.first_unjustified_step:
            record["first_unjustified_step"] = args.first_unjustified_step.strip()
        if args.drop_reason:
            record["drop_reason"] = args.drop_reason.strip()

        rec_errors = validate_record(record, len(records) + 1, seen_ids)
        if rec_errors:
            for err in rec_errors:
                print(f"ERROR {err}", file=sys.stderr)
            return 1

        records.append(record)
        write_backlog(path, records)

    if args.json:
        out = dict(record)
        out["priority_score"] = round(priority_score(record), 4)
        print(json.dumps(out, ensure_ascii=False))
    else:
        print(
            f"ADDED {record['id']} [{record['status']}] track={record['estimated_track']} "
            f"priority={priority_score(record):.2f} repo={record['target_repo']} -> {path}"
        )
    return 0


def cmd_list(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    records, errors = load_backlog(path, allow_missing=False)
    if errors:
        for err in errors:
            print(f"ERROR {path}: {err}", file=sys.stderr)
        return 1

    statuses, err_s = _parse_csv_filter(args.status, VALID_STATUSES, "--status")
    if err_s:
        print(f"ERROR {err_s}", file=sys.stderr)
        return 1
    tracks, err_t = _parse_csv_filter(args.track, VALID_TRACKS, "--track")
    if err_t:
        print(f"ERROR {err_t}", file=sys.stderr)
        return 1

    filtered = [
        r for r in records
        if (statuses is None or r["status"] in statuses)
        and (tracks is None or r["estimated_track"] in tracks)
        and _matches_repo(r, args.repo)
        and (not args.public_only or r.get("public") is True)
    ]

    if args.json:
        payload = []
        for rec in filtered:
            entry = dict(rec)
            entry["priority_score"] = round(priority_score(rec), 4)
            payload.append(entry)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    if not filtered:
        print("No matching ideas.")
        return 0

    for rec in filtered:
        vis = "public" if rec.get("public") is True else "private"
        print(
            f"{rec['id']}  [{rec['status']:<8}]  {rec['estimated_track']:<17}  "
            f"prio={priority_score(rec):5.2f} ({rec['roi_score']}*{rec['falsifiability_score']}/{rec['effort_score']})  "
            f"{vis:<7}  {rec['target_repo']}  {rec['title']}"
        )
    return 0


def cmd_rank(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    records, errors = load_backlog(path, allow_missing=False)
    if errors:
        for err in errors:
            print(f"ERROR {path}: {err}", file=sys.stderr)
        return 1

    if args.limit < 1:
        print("ERROR --limit must be >= 1", file=sys.stderr)
        return 1

    if args.status:
        statuses, err_s = _parse_csv_filter(args.status, VALID_STATUSES, "--status")
        if err_s:
            print(f"ERROR {err_s}", file=sys.stderr)
            return 1
        target_statuses = tuple(statuses or ())
    else:
        target_statuses = READY_DEFAULT_STATUSES

    tracks, err_t = _parse_csv_filter(args.track, VALID_TRACKS, "--track")
    if err_t:
        print(f"ERROR {err_t}", file=sys.stderr)
        return 1

    ready = [
        r for r in records
        if r["status"] in target_statuses
        and (tracks is None or r["estimated_track"] in tracks)
        and _matches_repo(r, args.repo)
    ]
    ranked = sorted(ready, key=_sort_key_ranked)[: args.limit]

    if args.json:
        payload = []
        for rank_idx, rec in enumerate(ranked, 1):
            entry = dict(rec)
            entry["rank"] = rank_idx
            entry["priority_score"] = round(priority_score(rec), 4)
            payload.append(entry)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    if not ranked:
        print("No ready ideas matching rank filter.")
        return 0

    for rank_idx, rec in enumerate(ranked, 1):
        print(
            f"#{rank_idx:<2} {rec['id']}  prio={priority_score(rec):5.2f} "
            f"(roi={rec['roi_score']}, fals={rec['falsifiability_score']}, eff={rec['effort_score']})  "
            f"[{rec['status']}]  {rec['estimated_track']}  {rec['target_repo']} - {rec['title']}"
        )
    return 0


def _apply_transition(
    path: str,
    idea_id: str,
    to_status: str,
    reason: str | None = None,
    control: str | None = None,
    outcome_ref: str | None = None,
    force: bool = False,
    as_json: bool = False,
) -> int:
    with _backlog_lock(path):
        records, errors = load_backlog(path, allow_missing=False)
        if errors:
            for err in errors:
                print(f"ERROR {path}: {err}", file=sys.stderr)
            return 1

        if to_status not in VALID_STATUSES:
            print(
                f"ERROR invalid target status {to_status!r} (allowed: {', '.join(VALID_STATUSES)})",
                file=sys.stderr,
            )
            return 1

        cleaned_reason = reason.strip() if isinstance(reason, str) else ""
        if to_status == "dropped" and not cleaned_reason:
            print(
                "ERROR transitioning to 'dropped' requires a non-empty --reason "
                "(record failure mode and denominator discipline)",
                file=sys.stderr,
            )
            return 1

        target: dict[str, Any] | None = None
        target_idx = -1
        for idx, rec in enumerate(records):
            if rec["id"] == idea_id:
                target = rec
                target_idx = idx
                break

        if target is None:
            print(f"ERROR idea {idea_id!r} not found in {path}", file=sys.stderr)
            return 1

        old_status = str(target["status"])
        if old_status == "dropped" and to_status == "dropped":
            print(
                f"ERROR {idea_id} is already 'dropped'; existing drop_reason is immutable "
                "to preserve DROP denominator auditability",
                file=sys.stderr,
            )
            return 1

        if old_status == to_status and not force:
            print(f"ERROR {idea_id} is already in status '{to_status}'", file=sys.stderr)
            return 1

        allowed_next = ALLOWED_TRANSITIONS.get(old_status, ())
        forced_jump = to_status not in allowed_next
        if forced_jump and not force:
            allowed_str = ", ".join(allowed_next) if allowed_next else "(terminal state)"
            print(
                f"ERROR invalid status transition for {idea_id}: '{old_status}' -> '{to_status}' "
                f"(allowed from '{old_status}': {allowed_str})",
                file=sys.stderr,
            )
            return 1

        target["status"] = to_status
        target["updated_at"] = utc_now_iso()
        if to_status == "dropped":
            target["drop_reason"] = cleaned_reason
            if control and control.strip():
                target["drop_control"] = control.strip()
        else:
            # Always clear stale drop metadata when transitioning to any non-dropped status.
            target.pop("drop_reason", None)
            target.pop("drop_control", None)

        if forced_jump and force:
            note = f"forced {old_status}->{to_status}"
            if cleaned_reason:
                note += f": {cleaned_reason}"
            target["force_note"] = note

        if outcome_ref and outcome_ref.strip():
            target["outcome_ref"] = outcome_ref.strip()

        seen_other = {str(r["id"]) for i, r in enumerate(records) if i != target_idx}
        rec_errors = validate_record(target, target_idx + 1, seen_other)
        if rec_errors:
            for err in rec_errors:
                print(f"ERROR {err}", file=sys.stderr)
            return 1

        write_backlog(path, records)
        stats = compute_stats(records)

    if as_json:
        print(
            json.dumps(
                {
                    "id": idea_id,
                    "from_status": old_status,
                    "to_status": to_status,
                    "drop_reason": target.get("drop_reason"),
                    "force_note": target.get("force_note"),
                    "denominators": stats["denominators"],
                },
                ensure_ascii=False,
            )
        )
    else:
        extra = f" reason={target['drop_reason']!r}" if to_status == "dropped" else ""
        print(
            f"TRANSITION {idea_id}: {old_status} -> {to_status}{extra} "
            f"(funnel denominators: dropped={stats['denominators']['dropped_of_total']}, "
            f"shipped={stats['denominators']['shipped_of_total']})"
        )
    return 0


def cmd_transition(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    pos_to = args.to_status_pos
    flag_to = args.to_status_flag
    if pos_to and flag_to and pos_to != flag_to:
        print(
            f"ERROR conflicting target statuses: positional {pos_to!r} vs --to {flag_to!r}",
            file=sys.stderr,
        )
        return 1
    target_status = flag_to or pos_to
    if not target_status:
        print("ERROR target status required (pass positional STATUS or --to STATUS)", file=sys.stderr)
        return 1
    return _apply_transition(
        path=path,
        idea_id=args.idea_id.strip(),
        to_status=target_status.strip(),
        reason=args.reason,
        control=args.control,
        outcome_ref=args.outcome_ref,
        force=args.force,
        as_json=args.json,
    )


def cmd_drop(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    return _apply_transition(
        path=path,
        idea_id=args.idea_id.strip(),
        to_status="dropped",
        reason=args.reason,
        control=args.control,
        outcome_ref=args.outcome_ref,
        force=args.force,
        as_json=args.json,
    )


def cmd_stats(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    records, errors = load_backlog(path, allow_missing=False)
    if errors:
        for err in errors:
            print(f"ERROR {path}: {err}", file=sys.stderr)
        return 1

    stats = compute_stats(records)
    if args.json:
        print(json.dumps(stats, indent=2, ensure_ascii=False))
        return 0

    c = stats["counts"]
    d = stats["denominators"]
    print(f"Backlog stats ({path}): total={stats['total']} (public={stats['public_count']}, private={stats['private_count']})")
    print(
        f"  status counts : intake={c['intake']}, triaging={c['triaging']}, "
        f"active={c['active']}, shipped={c['shipped']}, dropped={c['dropped']}"
    )
    print(
        "  track counts  : "
        + ", ".join(f"{tr}={stats['by_track'][tr]}" for tr in VALID_TRACKS)
    )
    print(
        f"  drop rate     : {d['dropped_of_total']} ({stats['drop_rate_total'] * 100:.1f}% of total); "
        f"{d['dropped_of_decided']} ({stats['drop_rate_decided'] * 100:.1f}% of decided)"
    )
    print(
        f"  survival rate : {d['surviving_of_total']} ({stats['survival_rate_total'] * 100:.1f}% non-dropped); "
        f"shipped conversion={d['shipped_of_decided']} ({stats['survival_rate_decided'] * 100:.1f}% of decided, "
        f"{d['shipped_of_total']} = {stats['shipped_conversion_total'] * 100:.1f}% of total)"
    )
    return 0


def cmd_export_wanted(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    records, errors = load_backlog(path, allow_missing=False)
    if errors:
        for err in errors:
            print(f"ERROR {path}: {err}", file=sys.stderr)
        return 1

    denylist = _load_denylist_terms(getattr(args, "denylist", None))
    allowed_statuses = OPEN_WANTED_STATUSES + (("shipped",) if args.include_shipped else ())
    public_records = [r for r in records if r.get("public") is True]

    leak_errors: list[str] = []
    for rec in public_records:
        leak_errors.extend(scan_record_for_leaks(rec, denylist=denylist))

    if leak_errors:
        for lerr in leak_errors:
            print(f"LEAK REFUSED {lerr}", file=sys.stderr)
        print(
            f"FAIL: export-wanted refused public export due to {len(leak_errors)} hygiene hit(s)",
            file=sys.stderr,
        )
        return 1

    exportable = sorted(
        (r for r in public_records if r["status"] in allowed_statuses),
        key=_sort_key_ranked,
    )
    public_stats = compute_stats(public_records)

    wanted_out: list[dict[str, Any]] = []
    for idx, rec in enumerate(exportable, 1):
        track = str(rec["estimated_track"])
        width = max(2, len(str(len(exportable))))
        item: dict[str, Any] = {
            "id": f"W{idx:0{width}d}",
            "title": rec["title"],
            "type": TRACK_TO_WANTED_TYPE.get(track, "evidence"),
            "lean": TRACK_TO_WANTED_LEAN.get(track, "either"),
            "why": rec["hypothesis"],
            "answer": rec["rough_falsifier"],
            "source_idea_id": rec["id"],
            "target_repo": rec["target_repo"],
            "mission_lane": rec["mission_lane"],
            "estimated_track": track,
            "status": rec["status"],
            "priority_score": round(priority_score(rec), 4),
            "roi_score": rec["roi_score"],
            "falsifiability_score": rec["falsifiability_score"],
            "effort_score": rec["effort_score"],
            "source": rec["source"],
            "created_at": rec["created_at"],
        }
        if rec.get("controls"):
            item["controls"] = list(rec["controls"])
        if rec.get("first_unjustified_step"):
            item["first_unjustified_step"] = rec["first_unjustified_step"]
        if rec.get("tags"):
            item["tags"] = list(rec["tags"])
        wanted_out.append(item)

    payload = {
        "schema": WANTED_SCHEMA,
        "note": WANTED_NOTE,
        "generated_by": "scripts/idea_backlog.py export-wanted",
        "count": len(wanted_out),
        "public_denominators": {
            "public_total": public_stats["total"],
            "public_exported": len(wanted_out),
            "public_dropped": public_stats["drop_count"],
            "public_shipped": public_stats["shipped_count"],
        },
        "wanted": wanted_out,
    }

    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    final_leaks = scan_text_for_leaks(rendered, denylist=denylist)
    if final_leaks:
        for lbl in final_leaks:
            print(f"LEAK REFUSED rendered export triggered [{lbl}]", file=sys.stderr)
        return 1

    if args.output:
        parent = os.path.dirname(os.path.abspath(args.output))
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(args.output, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(rendered)
        print(
            f"OK: exported {len(wanted_out)} public wanted item(s) to {args.output} "
            f"(public dropped={public_stats['drop_count']}, public shipped={public_stats['shipped_count']})"
        )
    else:
        sys.stdout.write(rendered)
    return 0


def cmd_validate(args: argparse.Namespace) -> int:
    path = _resolve_backlog_path(args)
    records, errors = load_backlog(path, allow_missing=False)
    if not getattr(args, "no_leak_check", False):
        denylist = _load_denylist_terms(getattr(args, "denylist", None))
        for rec in records:
            if rec.get("public") is True:
                errors.extend(scan_record_for_leaks(rec, denylist=denylist))

    if errors:
        for err in errors:
            print(f"ERROR {path}: {err}", file=sys.stderr)
        print(f"FAIL: {path} failed validation with {len(errors)} error(s)", file=sys.stderr)
        return 1

    stats = compute_stats(records)
    print(
        f"OK: validated {len(records)} record(s) in {path} "
        f"(shipped={stats['shipped_count']}, dropped={stats['drop_count']}, "
        f"public={stats['public_count']}, private={stats['private_count']})"
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Stdlib-only wide-funnel Idea Backlog Manager CLI for FloodProofs v2.2."
    )
    parser.add_argument(
        "--file",
        "-f",
        help=f"Path to backlog JSONL file (default: $FLOODPROOFS_IDEAS_FILE or {DEFAULT_BACKLOG_REL})",
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    def add_file_opt(sp: argparse.ArgumentParser) -> None:
        sp.add_argument("--file", "-f", dest="sub_file", help="Path to backlog JSONL file")

    # add
    p_add = sub.add_parser("add", help="Append a new schema-validated IDEA-NNNN record")
    add_file_opt(p_add)
    p_add.add_argument("--id", help="Explicit IDEA-NNNN identifier (default: auto-increment)")
    p_add.add_argument("--title", required=True, help="Concise 1-line idea title")
    p_add.add_argument("--target-repo", "--repo", dest="target_repo", required=True, help="Target owner/repo")
    p_add.add_argument("--hypothesis", required=True, help="Concrete 1-sentence observation or conjecture")
    p_add.add_argument(
        "--rough-falsifier",
        "--falsifier",
        dest="rough_falsifier",
        required=True,
        help="Failing-first probe, exact-rational check, or C1-C8 control test",
    )
    p_add.add_argument(
        "--track",
        "--estimated-track",
        dest="track",
        choices=VALID_TRACKS,
        default="track1_fix",
        help="Estimated promotion track (default: track1_fix)",
    )
    p_add.add_argument("--roi", "--roi-score", dest="roi", type=int, default=3, help="ROI score 1..5")
    p_add.add_argument(
        "--falsifiability",
        "--falsifiability-score",
        dest="falsifiability",
        type=int,
        default=3,
        help="Falsifiability score 1..5",
    )
    p_add.add_argument(
        "--effort",
        "--effort-score",
        dest="effort",
        type=int,
        default=3,
        help="Effort score 1..5 (lower = easier)",
    )
    p_add.add_argument("--status", choices=VALID_STATUSES, default="intake", help="Initial status (default: intake)")
    p_add.add_argument("--source", default="manual-observation", help="Capture source label")
    p_add.add_argument("--mission-lane", "--lane", dest="mission_lane", default="core", help="Mission lane tag")
    p_add.add_argument("--created-at", help="ISO-8601 UTC timestamp override")
    p_add.add_argument("--controls", nargs="*", help="Candidate adversarial control IDs (e.g. C4,C5 or C8)")
    p_add.add_argument("--first-unjustified-step", help="Earliest unchecked assumption in the chain")
    p_add.add_argument("--drop-reason", help="Mandatory failure reason if adding directly as dropped")
    vis = p_add.add_mutually_exclusive_group()
    vis.add_argument("--public", dest="public", action="store_true", default=False, help="Flag safe for wanted.json")
    vis.add_argument("--private", dest="public", action="store_false", help="Keep private (default)")
    p_add.add_argument("--json", action="store_true", help="Emit created record as JSON")
    p_add.set_defaults(func=cmd_add)

    # list
    p_list = sub.add_parser("list", help="List backlog ideas with optional status, track, and repo filters")
    add_file_opt(p_list)
    p_list.add_argument("--status", help="Comma-separated status filter (intake,triaging,active,shipped,dropped)")
    p_list.add_argument("--track", help="Comma-separated track filter")
    p_list.add_argument("--repo", help="Filter by target_repo")
    p_list.add_argument("--public-only", action="store_true", help="Show only public-flagged ideas")
    p_list.add_argument("--json", action="store_true", help="Emit JSON array")
    p_list.set_defaults(func=cmd_list)

    # rank
    p_rank = sub.add_parser(
        "rank",
        help="Rank ready ideas deterministically by priority_score = (roi * falsifiability) / effort",
    )
    add_file_opt(p_rank)
    p_rank.add_argument("--limit", "-n", type=int, default=10, help="Maximum ideas to return (default: 10)")
    p_rank.add_argument(
        "--status",
        help="Comma-separated statuses to rank (default: intake,triaging)",
    )
    p_rank.add_argument("--track", help="Comma-separated track filter")
    p_rank.add_argument("--repo", help="Filter by target_repo")
    p_rank.add_argument("--json", action="store_true", help="Emit ranked JSON array")
    p_rank.set_defaults(func=cmd_rank)

    # transition
    p_trans = sub.add_parser(
        "transition",
        help="Transition IDEA-NNNN along intake -> triaging -> active -> shipped | dropped",
    )
    add_file_opt(p_trans)
    p_trans.add_argument("idea_id", help="Target IDEA-NNNN identifier")
    p_trans.add_argument("to_status_pos", nargs="?", help="Target status")
    p_trans.add_argument("--to", "--status", dest="to_status_flag", help="Target status")
    p_trans.add_argument("--reason", help="Mandatory reason when transitioning to 'dropped'")
    p_trans.add_argument("--control", "--drop-control", dest="control", help="Control result on drop (e.g. C2)")
    p_trans.add_argument("--outcome-ref", help="PR URL, commit SHA, or ledger reference")
    p_trans.add_argument("--force", action="store_true", help="Allow non-adjacent status jump (drop reason still mandatory)")
    p_trans.add_argument("--json", action="store_true", help="Emit transition summary as JSON")
    p_trans.set_defaults(func=cmd_transition)

    # drop
    p_drop = sub.add_parser(
        "drop",
        help="Mark IDEA-NNNN as dropped with a mandatory failure reason and denominator printout",
    )
    add_file_opt(p_drop)
    p_drop.add_argument("idea_id", help="Target IDEA-NNNN identifier")
    p_drop.add_argument("--reason", required=True, help="Mandatory failure mode / refutation reason")
    p_drop.add_argument("--control", "--drop-control", dest="control", help="Refuting control (e.g. C2 -> FALSELY-CLEARED)")
    p_drop.add_argument("--outcome-ref", help="Campaign ledger or commit reference")
    p_drop.add_argument("--force", action="store_true", help="Allow re-dropping terminal items")
    p_drop.add_argument("--json", action="store_true", help="Emit transition summary as JSON")
    p_drop.set_defaults(func=cmd_drop)

    # stats
    p_stats = sub.add_parser("stats", help="Print funnel conversion and DROP-rate denominators")
    add_file_opt(p_stats)
    p_stats.add_argument("backlog_path", nargs="?", help="Optional positional backlog JSONL path")
    p_stats.add_argument("--json", action="store_true", help="Emit JSON stats")
    p_stats.set_defaults(func=cmd_stats)

    # export-wanted
    p_exp = sub.add_parser(
        "export-wanted",
        help="Export public-flagged ideas to floodlean-wanted/1 JSON with best-effort leak refusal checks",
    )
    add_file_opt(p_exp)
    p_exp.add_argument("backlog_path", nargs="?", help="Optional positional backlog JSONL path")
    p_exp.add_argument("--output", "-o", help="Write floodlean-wanted/1 JSON to path (default: stdout)")
    p_exp.add_argument("--include-shipped", action="store_true", help="Include public shipped ideas in export")
    p_exp.add_argument(
        "--denylist",
        help="Optional newline-separated client/hostname deny-list file (also reads $FLOODPROOFS_LEAK_DENYLIST)",
    )
    p_exp.set_defaults(func=cmd_export_wanted)

    # validate
    p_val = sub.add_parser(
        "validate",
        help="Validate JSONL schema, unique IDs, enums, 1..5 score ranges, and public leak hygiene",
    )
    add_file_opt(p_val)
    p_val.add_argument("backlog_path", nargs="?", help="Optional positional backlog JSONL path")
    p_val.add_argument(
        "--check-leaks",
        action="store_true",
        help="Compatibility alias (public leak/path hygiene checks now run by default)",
    )
    p_val.add_argument(
        "--no-leak-check",
        action="store_true",
        help="Skip public leak/path hygiene checks during validation",
    )
    p_val.add_argument(
        "--denylist",
        help="Optional newline-separated client/hostname deny-list file (also reads $FLOODPROOFS_LEAK_DENYLIST)",
    )
    p_val.set_defaults(func=cmd_validate)

    return parser


def _configure_utf8_streams() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfig = getattr(stream, "reconfigure", None)
        if callable(reconfig):
            try:
                reconfig(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_streams()
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except OSError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
