"""Shared schema, validation and status derivation for the FloodLean registry.

Standard library only. Field reference: ../registry/schema.md

Rule: agents assert, the builder derives. Stored files never carry status,
verification verdicts or review verdicts; those are computed here from events,
gate receipts and review ledgers.
"""

from __future__ import annotations

import datetime as _dt
import hashlib
import json
import os
import re

SCHEMA = 1

KINDS = ("thm", "find", "fix", "track", "paper", "infra")
VISIBILITY = ("internal", "collaborator", "public")
NOVELTY_CLASSES = ("applied", "formalization", "refinement", "candidate-novel")
STATUSES = (
    "idea", "grounded", "evidenced", "drafted", "in-review", "revising",
    "accepted", "published", "blocked", "refuted", "dropped",
)
LEAN_STATUSES = (
    "none", "planned", "stated", "spec-audited", "leaf-proved",
    "gate-passed-unsandboxed", "kernel-verified", "stale",
)
CLAIM_LEVELS = ("L1", "L2", "L3", "L4")
# What a submitter may ask for. Everything else is derived.
REQUESTABLE_STATUS = ("grounded", "evidenced", "drafted", "refuted", "dropped")
REQUESTABLE_LEAN = ("planned", "stated", "spec-audited", "leaf-proved")
EVENT_TYPES = (
    "note", "finding", "evidence", "claim", "release", "block", "unblock",
    "request-status", "new-item", "owner-decision", "pr-update", "feedback",
)
EXT_REF_KINDS = ("pr", "issue", "discussion", "commit")
EXT_REF_SEGMENTS = {"pr": "pull", "issue": "issues", "discussion": "discussions"}
EXT_REF_ROLES = ("fix", "upstream-issue", "docs", "infra", "reproducer", "pr-candidate")
PR_ACTIONS = (
    "planned", "opened", "draft", "updated", "conflict",
    "ci-pass", "ci-fail", "merged", "closed",
)
PR_ACTIONS_REQUIRING_EVIDENCE = frozenset({"merged", "closed", "ci-pass", "ci-fail"})
PR_ONLY_ACTIONS = frozenset({"merged", "draft", "ci-pass", "ci-fail"})
FEEDBACK_DISPOSITIONS = (
    "acknowledged", "confirmed", "confirmed-with-proposal",
    "needs-info", "declined", "addressed",
)
PAPER_FORMATS = (
    "research-article", "technical-note", "short-communication", "preprint", "workshop",
)
PAPER_STAGES = (
    "idea", "grounded", "evidenced", "drafted",
    "in-review", "revising", "accepted", "published",
)
SEVERITIES = ("blocker", "major", "minor", "question")
FINDING_STATES = ("open", "addressed", "verified", "rejected-response")
RESPONSE_TYPES = ("fix", "rebut", "narrow-claim", "defer")
VERDICTS = ("verified", "mismatch", "unresolved", "no-identifier")

DERIVED_KEYS = frozenset({
    "status", "lean_status", "review", "review_state", "review_status",
    "provenance", "kernel_verified", "derived", "state", "verdict", "applied",
    "doi_verified", "cert" + "ified",
})

ID_RE = re.compile(r"(thm|find|fix|track|paper|infra)-[a-z0-9-]{3,60}")
EVENT_ID_RE = re.compile(r"\d{8}T\d{6}Z-[a-z0-9][a-z0-9-]{0,39}-[0-9a-f]{8}")
AGENT_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,59}")
TS_RE = re.compile(r"(\d{4})-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)Z")
DATE_RE = re.compile(r"\d{4}-\d\d-\d\d")
SHA256_RE = re.compile(r"[0-9a-f]{64}")
COMMIT_RE = re.compile(r"[0-9a-f]{7,40}|unknown")
FINDING_ID_RE = re.compile(r"(?:[A-Z][A-Za-z0-9]*-)?[BMmQ]\d{1,3}")
RUN_ID_RE = re.compile(r"\d{8}T\d{4}Z-[a-z0-9-]{1,40}")
DECL_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]{0,199}")
DOMAIN_RE = re.compile(r"(?:domains/[a-z0-9][a-z0-9_-]{0,40}|formal)")
URL_RE = re.compile(r"https://[A-Za-z0-9._-]+(?:/[^\s<>\"']*)?")
REPO_SLUG_RE = re.compile(r"[A-Za-z0-9._-]+/[A-Za-z0-9._-]+")
GITHUB_HANDLE_RE = re.compile(r"@[A-Za-z0-9-]{1,39}")
GITHUB_FEEDBACK_URL_RE = re.compile(
    r"https://github\.com/([A-Za-z0-9._-]+/[A-Za-z0-9._-]+)/(?:issues|pull|discussions)/([1-9]\d*)(?:#[A-Za-z0-9._-]+)?"
)

SIZE_LIMITS = {
    "item": 16 * 1024,
    "event": 16 * 1024,
    "certificate": 128 * 1024,
    "citation": 32 * 1024,
    "run": 64 * 1024,
    "ledger": 256 * 1024,
    "novelty": 64 * 1024,
    "campaign_ledger": 256 * 1024,
    "log": 4 * 1024 * 1024,
}
MAX_SUMMARY = 200
MAX_BODY = 4000
MAX_EVIDENCE = 32
MAX_CLAIM_DAYS = 14

GATE_STEPS = ("1/7", "1b/7", "2/7", "3/7", "4/7", "5/7", "6/7", "7/7")

# Closed legacy-unbound map (empty for FloodLean; every log must carry step-1b tree binding).
LEGACY_UNBOUND_LOGS: dict[str, str] = {}

# An 'owner-decision' signed by a model is invalid. The converse proves nothing:
# any other name is still unverified and has no effect without signed tags.
MODEL_AGENT_RE = re.compile(
    r"(?i)(?<![a-z])(?:claude|sonnet|opus|haiku|fable|gemini|codex|llm|agent|bot)(?![a-z])|gpt-?\d"
)

# --------------------------------------------------------------------------
# Secret and internal-address scanner
# --------------------------------------------------------------------------

_OCT = r"(?:25[0-5]|2[0-4]\d|1?\d?\d)"
SECRET_PATTERNS = (
    ("github-token", r"gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{22,}"),
    ("pypi-token", r"pypi-[A-Za-z0-9_-]{32,}"),
    ("aws-access-key", r"(?<![A-Z0-9])(?:AKIA|ASIA)[0-9A-Z]{16}(?![A-Z0-9])"),
    ("llm-api-key", r"(?<![A-Za-z0-9-])sk-(?:ant-|proj-)?[A-Za-z0-9_-]{32,}"),
    ("slack-token", r"xox[abprs]-[A-Za-z0-9-]{10,}"),
    ("linear-key", r"lin_api_[A-Za-z0-9]{20,}"),
    ("private-key", r"-----BEGIN [A-Z ]{0,20}PRIVATE KEY-----"),
    ("jwt", r"eyJ[A-Za-z0-9_-]{10,}\.eyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}"),
    ("assigned-secret",
     r"(?i:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token)"
     r"[\"']?\s{0,3}[:=]\s{0,3}[\"'][^\"'\s]{8,}[\"']"),
    ("internal-ip",
     r"(?<![\d.])(?:10(?:\." + _OCT + r"){3}"
     r"|192\.168(?:\." + _OCT + r"){2}"
     r"|172\.(?:1[6-9]|2\d|3[01])(?:\." + _OCT + r"){2}"
     r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])(?:\." + _OCT + r"){2})"
     r"(?!\d|\.\d)"),
    ("credential-file",
     r"(?i:gh " + r"pat\.txt|pypi " + r"token\.txt|id_" + r"ed25519|id_" + r"rsa)"),
)
_SECRET_RES = tuple((name, re.compile(rx)) for name, rx in SECRET_PATTERNS)
_PREFILTER = re.compile(
    r"gh[pousr]_|github_pat_|pypi-|AKIA|ASIA|sk-|xox|lin_api_|-----BEGIN|eyJ"
    r"|(?i:passw|secret|api[_-]?key|token|id_" + r"ed25519|id_" + r"rsa|gh " + r"pat)"
    r"|10\.\d{1,3}\.|192\.168\.|172\.\d\d\.|100\.\d{2,3}\."
)


def scan_secrets(text):
    """Return the names of the secret patterns found in *text* (never the match)."""
    if not _PREFILTER.search(text):
        return []
    return [name for name, rx in _SECRET_RES if rx.search(text)]


def _strings(value, out):
    if isinstance(value, str):
        out.append(value)
    elif isinstance(value, dict):
        for key, sub in value.items():
            out.append(key)
            _strings(sub, out)
    elif isinstance(value, list):
        for sub in value:
            _strings(sub, out)


# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------

def lf(data):
    return data.replace(b"\r\n", b"\n")


def sha256_lf(data):
    return hashlib.sha256(lf(data)).hexdigest()


def parse_ts(text):
    match = TS_RE.fullmatch(text) if isinstance(text, str) else None
    if not match:
        return None
    try:
        return _dt.datetime(*(int(g) for g in match.groups()), tzinfo=_dt.timezone.utc)
    except ValueError:
        return None


def format_ts(moment):
    return moment.astimezone(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def rel_path_error(path):
    """String-only check that *path* is a clean repo-relative POSIX path."""
    if not isinstance(path, str) or not path or len(path) > 300:
        return "must be a non-empty relative path (300 characters at most)"
    if "\\" in path or ":" in path or path.startswith("/") or any(ord(c) < 32 for c in path):
        return "must be a repo-relative path with forward slashes: %r" % path
    parts = path.split("/")
    if any(p in ("", ".", "..") for p in parts):
        return "must stay inside the repository: %r" % path
    if parts[0].lower() == ".git":
        return "may not point into .git"
    return None


def safe_bibkey(key):
    return re.sub(r"[^A-Za-z0-9._-]", "_", key)[:100]


def load_json_bytes(data):
    def no_duplicates(pairs):
        out = {}
        for key, value in pairs:
            if key in out:
                raise ValueError("duplicate key %r" % key)
            out[key] = value
        return out

    def no_constants(name):
        raise ValueError("non-standard JSON constant %s" % name)

    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates,
                      parse_constant=no_constants)


class Issues:
    def __init__(self):
        self.errors = []
        self.warnings = []

    def error(self, where, message):
        self.errors.append("%s: %s" % (where, message))

    def warn(self, where, message):
        self.warnings.append("%s: %s" % (where, message))


def check_keys(obj, required, optional, where, issues):
    """Reject missing, unknown and derived keys. Returns True if obj is a dict."""
    if not isinstance(obj, dict):
        issues.error(where, "expected a JSON object")
        return False
    for key in required:
        if key not in obj:
            issues.error(where, "missing key '%s'" % key)
    for key in obj:
        if key in required or key in optional:
            continue
        if key in DERIVED_KEYS:
            issues.error(where, "derived key '%s' may not be stored (the builder computes it)" % key)
        else:
            issues.error(where, "unknown key '%s'" % key)
    return True


def _text(obj, key, where, issues, limit, required=True, one_line=False):
    value = obj.get(key)
    if value is None and not required:
        return
    if not isinstance(value, str) or (required and not value.strip()):
        issues.error(where, "'%s' must be a non-empty string" % key)
        return
    if len(value) > limit:
        issues.error(where, "'%s' is longer than %d characters" % (key, limit))
    if one_line and ("\n" in value or "\r" in value):
        issues.error(where, "'%s' must be a single line" % key)


def _enum(obj, key, allowed, where, issues, required=True):
    if key not in obj and not required:
        return
    if obj.get(key) not in allowed:
        issues.error(where, "'%s' must be one of %s" % (key, ", ".join(map(str, allowed))))


def _schema(obj, where, issues):
    if obj.get("schema") != SCHEMA or isinstance(obj.get("schema"), bool):
        issues.error(where, "'schema' must be %d" % SCHEMA)


def _evidence_list(value, where, issues):
    if value is None:
        return []
    if not isinstance(value, list) or len(value) > MAX_EVIDENCE:
        issues.error(where, "'evidence' must be a list of at most %d paths" % MAX_EVIDENCE)
        return []
    good = []
    for path in value:
        problem = rel_path_error(path)
        if problem:
            issues.error(where, "evidence path " + problem)
        else:
            good.append(path)
    return good


_ESCAPE_RE = re.compile(r"^(?:[\\/]|[A-Za-z]:)|(?:^|[\\/])\.\.(?:[\\/]|$)")


def _locator_list(value, where, issues):
    """Review evidence may be a path, file:line or a source locator, never an escape."""
    if value is None:
        return
    if not isinstance(value, list) or len(value) > MAX_EVIDENCE or not all(
            isinstance(v, str) and 0 < len(v) <= 400 for v in value):
        issues.error(where, "'evidence' must be a list of short strings")
        return
    for entry in value:
        if _ESCAPE_RE.search(entry):
            issues.error(where, "evidence must be repo-relative: %r" % entry)


def locator_path(entry):
    """The repo-relative file named by 'path' or 'path:line', else None."""
    path = re.sub(r":L?\d+(?:-L?\d+)?$", "", entry)
    return None if rel_path_error(path) else path


def _secrets(obj, where, issues):
    out = []
    _strings(obj, out)
    for name in scan_secrets("\n".join(out)):
        issues.error(where, "possible secret or internal address (%s)" % name)


# --------------------------------------------------------------------------
# Record validators
# --------------------------------------------------------------------------

ITEM_REQUIRED = ("schema", "id", "kind", "title", "summary", "owner", "created", "visibility")
ITEM_OPTIONAL = ("uses", "lean", "novelty", "evidence", "code", "caveat", "external_refs", "paper")


def _validate_ext_ref(entry, where, issues):
    if not check_keys(entry, ("kind", "repo", "url"), ("number", "base", "role", "title"),
                      where, issues):
        return
    _enum(entry, "kind", EXT_REF_KINDS, where, issues)
    kind = entry.get("kind")
    repo = entry.get("repo")
    repo_ok = isinstance(repo, str) and len(repo) <= 120 and bool(REPO_SLUG_RE.fullmatch(repo))
    if not repo_ok:
        issues.error(where, "'repo' must be an owner/name repository slug")
    url = entry.get("url")
    url_ok = isinstance(url, str) and len(url) <= 300 and bool(URL_RE.fullmatch(url))
    if not url_ok:
        issues.error(where, "'url' must be an https:// URL (300 characters at most)")
    number = entry.get("number")
    number_ok = number is None or (not isinstance(number, bool) and isinstance(number, int) and number >= 1)
    if not number_ok:
        issues.error(where, "'number' must be a positive integer")
    if url_ok and repo_ok and kind in EXT_REF_KINDS:
        if not url.startswith("https://github.com/"):
            issues.error(where, "'url' must be a github.com URL (https://github.com/...)")
        elif kind in EXT_REF_SEGMENTS:
            seg = EXT_REF_SEGMENTS[kind]
            if isinstance(number, int) and not isinstance(number, bool) and number >= 1:
                expected = "https://github.com/%s/%s/%d" % (repo, seg, number)
                if url != expected:
                    issues.error(where, "'url' must equal %r to match kind, repo and number" % expected)
            elif number is None:
                pat = re.compile(r"https://github\.com/%s/%s/[1-9]\d*" % (re.escape(repo), seg))
                if not pat.fullmatch(url):
                    issues.error(where, "'url' must match https://github.com/%s/%s/<number>" % (repo, seg))
        elif kind == "commit":
            pat = re.compile(r"https://github\.com/%s/commit/[0-9a-f]{7,40}" % re.escape(repo))
            if not pat.fullmatch(url):
                issues.error(where, "'url' must match https://github.com/%s/commit/<sha>" % repo)
    _text(entry, "base", where, issues, 120, required=False, one_line=True)
    _enum(entry, "role", EXT_REF_ROLES, where, issues, required=False)
    _text(entry, "title", where, issues, 160, required=False, one_line=True)


def validate_item(obj, where, issues, expect_id=None):
    if not check_keys(obj, ITEM_REQUIRED, ITEM_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    item_id = obj.get("id")
    if not isinstance(item_id, str) or not ID_RE.fullmatch(item_id):
        issues.error(where, "'id' must match <kind>-<slug> (lowercase)")
    else:
        if expect_id is not None and item_id != expect_id:
            issues.error(where, "'id' %r does not match the file name %r" % (item_id, expect_id))
        if obj.get("kind") != item_id.split("-", 1)[0]:
            issues.error(where, "'kind' must equal the id prefix")
    _enum(obj, "kind", KINDS, where, issues)
    _enum(obj, "visibility", VISIBILITY, where, issues)
    _text(obj, "title", where, issues, 160, one_line=True)
    _text(obj, "summary", where, issues, 600)
    _text(obj, "owner", where, issues, 60, one_line=True)
    _text(obj, "caveat", where, issues, 400, required=False)
    if not isinstance(obj.get("created"), str) or not DATE_RE.fullmatch(obj.get("created") or ""):
        issues.error(where, "'created' must be YYYY-MM-DD")
    uses = obj.get("uses", [])
    if not isinstance(uses, list) or not all(isinstance(u, str) and ID_RE.fullmatch(u) for u in uses):
        issues.error(where, "'uses' must be a list of item ids")
    elif len(set(uses)) != len(uses):
        issues.error(where, "'uses' lists an item twice")
    lean = obj.get("lean")
    if lean is not None and check_keys(
            lean, ("module", "declarations"), ("domain", "extra_modules", "claim_level"),
            where + " lean", issues):
        domain = lean.get("domain")
        if domain is not None and (not isinstance(domain, str) or not DOMAIN_RE.fullmatch(domain)):
            issues.error(where, "'lean.domain' must be 'domains/<name>' or 'formal'")
        _enum(lean, "claim_level", CLAIM_LEVELS, where + " lean", issues, required=False)
        modules = [lean.get("module")] + list(lean.get("extra_modules") or [])
        if not all(isinstance(m, str) and DECL_RE.fullmatch(m) for m in modules):
            issues.error(where, "'lean.module' must be a Lean module name")
        decls = lean.get("declarations")
        if not isinstance(decls, list) or not all(
                isinstance(d, str) and DECL_RE.fullmatch(d) for d in decls):
            issues.error(where, "'lean.declarations' must be a list of declaration names")
    novelty = obj.get("novelty")
    if novelty is not None and check_keys(novelty, ("class", "record"), (), where + " novelty", issues):
        _enum(novelty, "class", NOVELTY_CLASSES, where, issues)
        record = novelty.get("record")
        if record is not None and rel_path_error(record):
            issues.error(where, "'novelty.record' " + rel_path_error(record))
    code = obj.get("code", [])
    if not isinstance(code, list) or len(code) > MAX_EVIDENCE:
        issues.error(where, "'code' must be a list of code pointers")
    else:
        for entry in code:
            if check_keys(entry, ("repo", "path"), ("line", "commit"), where + " code", issues):
                _text(entry, "repo", where, issues, 80, one_line=True)
                if rel_path_error(entry.get("path")):
                    issues.error(where, "'code.path' " + rel_path_error(entry.get("path")))
                line = entry.get("line")
                if line is not None and (not isinstance(line, int) or line < 1):
                    issues.error(where, "'code.line' must be a positive integer")
                commit = entry.get("commit")
                if commit is not None and not (isinstance(commit, str) and COMMIT_RE.fullmatch(commit)):
                    issues.error(where, "'code.commit' must be a commit hash")
    ext_refs = obj.get("external_refs")
    if ext_refs is not None:
        if not isinstance(ext_refs, list) or len(ext_refs) > MAX_EVIDENCE:
            issues.error(where, "'external_refs' must be a list of at most %d references" % MAX_EVIDENCE)
        else:
            seen_urls = set()
            for entry in ext_refs:
                _validate_ext_ref(entry, where + " external_refs", issues)
                if isinstance(entry, dict) and isinstance(entry.get("url"), str):
                    if entry["url"] in seen_urls:
                        issues.error(where, "'external_refs' lists %r twice" % entry["url"])
                    seen_urls.add(entry["url"])
    paper = obj.get("paper")
    if paper is not None:
        if obj.get("kind") != "paper":
            issues.error(where, "'paper' metadata is only valid on paper items")
        elif check_keys(paper, ("venue",), ("format", "manuscript"), where + " paper", issues):
            _text(paper, "venue", where, issues, 120, one_line=True)
            _enum(paper, "format", PAPER_FORMATS, where, issues, required=False)
            _text(paper, "manuscript", where, issues, 200, required=False, one_line=True)
    _evidence_list(obj.get("evidence"), where, issues)
    _secrets(obj, where, issues)


EVENT_REQUIRED = ("schema", "event_id", "item", "type", "agent", "task", "ts", "summary")
EVENT_OPTIONAL = ("body", "evidence", "expect_status", "requested_status", "requested_lean",
                  "expires", "item_record", "supersedes", "pr_ref", "pr_action", "feedback")


def validate_event(obj, where, issues, expect_item=None, expect_id=None):
    if not check_keys(obj, EVENT_REQUIRED, EVENT_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    event_id, item, etype = obj.get("event_id"), obj.get("item"), obj.get("type")
    if not isinstance(event_id, str) or not EVENT_ID_RE.fullmatch(event_id):
        issues.error(where, "'event_id' must be <YYYYMMDDTHHMMSSZ>-<agent>-<8 hex>")
    elif expect_id is not None and event_id != expect_id:
        issues.error(where, "'event_id' does not match the file name")
    if not isinstance(item, str) or not ID_RE.fullmatch(item):
        issues.error(where, "'item' is not a valid item id")
    elif expect_item is not None and item != expect_item:
        issues.error(where, "'item' %r does not match the directory %r" % (item, expect_item))
    _enum(obj, "type", EVENT_TYPES, where, issues)
    if not isinstance(obj.get("agent"), str) or not AGENT_RE.fullmatch(obj.get("agent") or ""):
        issues.error(where, "'agent' must be a short identifier (letters, digits, . _ : -)")
    elif etype == "owner-decision" and MODEL_AGENT_RE.search(obj["agent"]):
        issues.error(where, "invalid owner-decision: submitted by an agent (%s)" % obj["agent"])
    _text(obj, "task", where, issues, 120, one_line=True)
    _text(obj, "summary", where, issues, MAX_SUMMARY, one_line=True)
    _text(obj, "body", where, issues, MAX_BODY, required=False)
    moment = parse_ts(obj.get("ts"))
    if moment is None:
        issues.error(where, "'ts' must be UTC, YYYY-MM-DDTHH:MM:SSZ")
    evidence = _evidence_list(obj.get("evidence"), where, issues)
    _enum(obj, "expect_status", STATUSES, where, issues, required=False)

    wants_status, wants_lean = obj.get("requested_status"), obj.get("requested_lean")
    if etype == "request-status":
        if wants_status is None and wants_lean is None:
            issues.error(where, "request-status needs 'requested_status' or 'requested_lean'")
        if wants_status is not None and wants_status not in REQUESTABLE_STATUS:
            issues.error(where, "'requested_status' %r cannot be requested; allowed: %s "
                         "(anything higher is derived)" % (wants_status, ", ".join(REQUESTABLE_STATUS)))
        if wants_lean is not None and wants_lean not in REQUESTABLE_LEAN:
            issues.error(where, "'requested_lean' %r cannot be requested; allowed: %s "
                         "(gate results come only from verification receipts)"
                         % (wants_lean, ", ".join(REQUESTABLE_LEAN)))
        if not evidence:
            issues.error(where, "request-status needs at least one evidence path")
    elif wants_status is not None or wants_lean is not None:
        issues.error(where, "'requested_*' is only valid on request-status events")

    if etype == "claim":
        expires = parse_ts(obj.get("expires"))
        if expires is None:
            issues.error(where, "claim needs 'expires' (UTC timestamp)")
        elif moment is not None and not (
                _dt.timedelta(0) < expires - moment <= _dt.timedelta(days=MAX_CLAIM_DAYS)):
            issues.error(where, "'expires' must be after 'ts' and within %d days" % MAX_CLAIM_DAYS)
    elif "expires" in obj:
        issues.error(where, "'expires' is only valid on claim events")

    if etype == "new-item":
        if "item_record" not in obj:
            issues.error(where, "new-item needs 'item_record'")
        else:
            validate_item(obj["item_record"], where + " item_record", issues, expect_id=item)
    elif "item_record" in obj:
        issues.error(where, "'item_record' is only valid on new-item events")

    if etype == "pr-update":
        _enum(obj, "pr_action", PR_ACTIONS, where, issues)
        if obj.get("pr_action") in PR_ACTIONS_REQUIRING_EVIDENCE and not evidence:
            issues.error(where, "pr-update with pr_action %r needs at least one evidence path "
                         "(e.g. a saved gh pr view snapshot)" % obj.get("pr_action"))
        if obj.get("pr_ref") is not None:
            _validate_ext_ref(obj["pr_ref"], where + " pr_ref", issues)
    elif "pr_action" in obj or "pr_ref" in obj:
        issues.error(where, "'pr_action' and 'pr_ref' are only valid on pr-update events")

    if etype == "feedback":
        fb = obj.get("feedback")
        if fb is None:
            issues.error(where, "feedback event needs 'feedback'")
        elif check_keys(fb, ("author", "date", "url", "disposition"), ("repo", "number"),
                        where + " feedback", issues):
            author = fb.get("author")
            if not isinstance(author, str) or not GITHUB_HANDLE_RE.fullmatch(author):
                issues.error(where, "'feedback.author' must be a single GitHub handle (@username)")
            fdate = fb.get("date")
            if not isinstance(fdate, str) or (
                    parse_ts(fdate) is None and not DATE_RE.fullmatch(fdate)):
                issues.error(where, "'feedback.date' must be YYYY-MM-DD or UTC YYYY-MM-DDTHH:MM:SSZ")
            furl = fb.get("url")
            furl_ok = isinstance(furl, str) and len(furl) <= 300 and bool(URL_RE.fullmatch(furl))
            if not furl_ok:
                issues.error(where, "'feedback.url' must be an https:// URL (300 characters at most)")
            _enum(fb, "disposition", FEEDBACK_DISPOSITIONS, where, issues)
            frepo = fb.get("repo")
            frepo_ok = frepo is None or (isinstance(frepo, str) and len(frepo) <= 120
                                         and bool(REPO_SLUG_RE.fullmatch(frepo)))
            if not frepo_ok:
                issues.error(where, "'feedback.repo' must be an owner/name repository slug")
            fnum = fb.get("number")
            fnum_ok = fnum is None or (not isinstance(fnum, bool) and isinstance(fnum, int) and fnum >= 1)
            if not fnum_ok:
                issues.error(where, "'feedback.number' must be a positive integer")
            if furl_ok:
                match = GITHUB_FEEDBACK_URL_RE.fullmatch(furl)
                if not match:
                    issues.error(where, "'feedback.url' must be a github.com issue, pull request "
                                 "or discussion URL (https://github.com/<owner>/<repo>/(issues|pull|discussions)/<n>[#anchor])")
                else:
                    url_repo, url_num = match.group(1), int(match.group(2))
                    if frepo is not None and frepo_ok and url_repo != frepo:
                        issues.error(where, "'feedback.url' repo %r does not match 'feedback.repo' %r"
                                     % (url_repo, frepo))
                    if fnum is not None and fnum_ok and url_num != fnum:
                        issues.error(where, "'feedback.url' number %d does not match 'feedback.number' %d"
                                     % (url_num, fnum))
    elif "feedback" in obj:
        issues.error(where, "'feedback' is only valid on feedback events")

    supersedes = obj.get("supersedes")
    if supersedes is not None and not (isinstance(supersedes, str) and EVENT_ID_RE.fullmatch(supersedes)):
        issues.error(where, "'supersedes' must be an event id")
    _secrets(obj, where, issues)


def theorem_list_sha256(names):
    """The digest gate.sh prints as COMPARATOR_THEOREMS_SHA256."""
    return hashlib.sha256("".join(n + "\n" for n in names).encode("utf-8")).hexdigest()


def _header(lines, step):
    return next((i for i, line in enumerate(lines) if line.startswith("== %s " % step)), None)


_DOMAIN_NAME_RE = re.compile(r"[a-z0-9][a-z0-9_-]{0,40}")
GATE_VERSIONS = (2, 3)


def normalize_domain(raw):
    """Canonical 'domains/<name>' (or 'formal') for a DOMAIN= value, or None if it has none.

    gate.sh v3 always prints the canonical id. Older runners passed an absolute scratch path such
    as '/tmp/floodlean-tier-a-x/src/domains/swmm'; its last two components still name the domain,
    so it is normalized rather than silently dropped (DF-B1). Anything else is not a domain id.
    """
    if not isinstance(raw, str):
        return None
    value = raw.strip()
    if DOMAIN_RE.fullmatch(value):
        return value
    parts = [p for p in re.split(r"[\\/]+", value) if p not in ("", ".")]
    if ".." in parts:
        return None
    if len(parts) >= 2 and parts[-2] == "domains" and _DOMAIN_NAME_RE.fullmatch(parts[-1]):
        return "domains/" + parts[-1]
    if parts and parts[-1] == "formal" and len(parts) >= 2:
        return "formal"
    return None


def _log_domain(lines):
    """(canonical domain or None, error or None) from the DOMAIN= line(s) of a gate log.

    No DOMAIN= line gives (None, None). A DOMAIN= line that is duplicated, outside step 1b, or
    not normalizable is an error, never a silent None.
    """
    start, stop = _header(lines, "1b/7"), _header(lines, "2/7")
    hits = [i for i, line in enumerate(lines) if line.startswith("DOMAIN=")]
    if not hits:
        return None, None
    if len(hits) != 1:
        return None, "the log has %d DOMAIN= lines" % len(hits)
    if start is None or stop is None or not start < hits[0] < stop:
        return None, "the DOMAIN= line is not inside step 1b"
    raw = lines[hits[0]][len("DOMAIN="):]
    domain = normalize_domain(raw)
    if domain is None:
        return None, "DOMAIN=%r is not a canonical 'domains/<name>' id" % raw.strip()[:120]
    return domain, None


def _binding(lines):
    """(tree hash, theorem names, optional domain) printed by gate.sh in step 1b."""
    start, stop = _header(lines, "1b/7"), _header(lines, "2/7")
    found = {}
    for key in ("FORMAL_TREE_SHA256", "COMPARATOR_THEOREMS_SHA256", "COMPARATOR_THEOREMS"):
        hits = [i for i, line in enumerate(lines) if line.startswith(key + "=")]
        if len(hits) != 1 or start is None or stop is None or not start < hits[0] < stop:
            return None, [], None
        found[key] = lines[hits[0]][len(key) + 1:]
    domain = _log_domain(lines)[0]
    tree, names = found["FORMAL_TREE_SHA256"], found["COMPARATOR_THEOREMS"].split()
    if (not SHA256_RE.fullmatch(tree) or not names
            or theorem_list_sha256(names) != found["COMPARATOR_THEOREMS_SHA256"]):
        return None, [], None
    return tree, names, domain


def _exported(lines):
    """Names on the comparator's single 'Exporting #[...] from Solution' line."""
    start = _header(lines, "7/7")
    if start is None:
        return []
    hits = [m.group(1) for m in (re.fullmatch(r"Exporting #\[(.*)\] from Solution", line)
                                 for line in lines[start:]) if m]
    return hits[0].split(", ") if len(hits) == 1 else []


def _step_positions(lines):
    return {s: [i for i, line in enumerate(lines) if line.startswith("== %s " % s)]
            for s in GATE_STEPS}


def parse_gate_log(text):
    """Derive gate facts from a gate.sh log. Conservative by design."""
    lines = [line.rstrip() for line in text.replace("\r\n", "\n").split("\n")]
    step_hits = _step_positions(lines)
    steps_present = {s for s, hits in step_hits.items() if hits}
    steps_unique = all(len(step_hits[s]) == 1 for s in GATE_STEPS)
    steps_in_order = (steps_unique
                      and [step_hits[s][0] for s in GATE_STEPS]
                      == sorted(step_hits[s][0] for s in GATE_STEPS))
    s1 = step_hits["1/7"][0] if len(step_hits["1/7"]) == 1 else None
    s1b = step_hits["1b/7"][0] if len(step_hits["1b/7"]) == 1 else None
    s2 = step_hits["2/7"][0] if len(step_hits["2/7"]) == 1 else None
    s7 = step_hits["7/7"][0] if len(step_hits["7/7"]) == 1 else None

    tree, theorems, domain = _binding(lines)
    log_domain, domain_error = _log_domain(lines)
    if domain is None:
        domain = log_domain
    ver_hits = [i for i, line in enumerate(lines) if line.startswith("GATE_SH_VERSION=")]
    gate_version = 1
    if len(ver_hits) == 1 and s1b is not None and s2 is not None and s1b < ver_hits[0] < s2:
        for version in GATE_VERSIONS:
            if lines[ver_hits[0]] == "GATE_SH_VERSION=%d" % version:
                gate_version = version

    pre_step1 = lines[:s1] if s1 is not None else lines
    commit_hits = [m for m in (
        re.fullmatch(r"\[meta\] commit=([0-9a-f]{7,40}) source=([A-Za-z0-9._-]+)(?: .*)?", line)
        for line in pre_step1) if m]
    if len(commit_hits) == 1:
        log_commit, log_source = commit_hits[0].group(1), commit_hits[0].group(2)
    else:
        log_commit = log_source = None
    clean_archive = log_commit is not None and log_source == "git-archive"

    pristine_exits = [line for line in pre_step1 if line.startswith("[pristine] lake comparator exit=")]
    pristine = (s1 is not None and bool(pristine_exits)
                and all(line == "[pristine] lake comparator exit=0" for line in pristine_exits))

    sandbox_lines = (lines[s7 + 1:] if s7 is not None else []) if gate_version >= 2 else pre_step1
    modes = [line for line in sandbox_lines if line.startswith("[sandbox] mode=")]
    sandboxed = (bool(modes)
                 and all(line.startswith("[sandbox] mode=bubblewrap") for line in modes)
                 and "inadvisably-no-sandbox" not in text)

    exit_codes = [int(m.group(1)) for m in
                  (re.match(r"\[timing\] .*\bexit_code=(\d+)", line) for line in lines) if m]
    gp_hits = [i for i, line in enumerate(lines) if line == "GATE PASS"]
    gp_idx = gp_hits[0] if len(gp_hits) == 1 else None
    ok_hits = [i for i in range(s7 + 1, len(lines)) if lines[i] == "Your solution is okay!"] if s7 is not None else []
    pass_anchored = False
    if s7 is not None and gp_idx is not None and len(ok_hits) == 1 and s7 < ok_hits[0] < gp_idx:
        between = [line for line in lines[ok_hits[0] + 1:gp_idx] if line.strip()]
        if gate_version == 1:
            pass_anchored = between == []
        else:
            pass_anchored = tree is not None and between == ["FORMAL_TREE_SHA256_FINAL=" + tree]

    passed = (steps_in_order
              and pass_anchored
              and not any(line.startswith("GATE FAIL") for line in lines)
              and all(code == 0 for code in exit_codes))

    step7_slice = (lines[s7 + 1:gp_idx] if (s7 is not None and gp_idx is not None and gp_idx > s7)
                   else (lines[s7 + 1:] if s7 is not None else []))
    paranoid = any(line.startswith("Lean paranoid kernel accepts") for line in step7_slice)

    host = job = None
    for line in pre_step1:
        match = re.match(r"\[meta\] host=(\S+) job=(\S+)", line)
        if match:
            host = match.group(1)
            job = int(match.group(2)) if match.group(2).isdigit() else None
    return {
        "domain": domain,
        "domain_error": domain_error,
        "tree": tree,
        "theorems": theorems,
        "exported": _exported(lines),
        "result": "pass" if passed else "fail",
        "sandbox": "bubblewrap" if sandboxed else "unsandboxed",
        "paranoid": paranoid,
        "pristine": pristine,
        "gate_version": gate_version,
        "commit": log_commit,
        "source": log_source,
        "clean_archive": clean_archive,
        "host": host,
        "job_id": job,
        "missing_steps": [s for s in GATE_STEPS if s not in steps_present],
    }


CERT_REQUIRED = ("schema", "created", "result", "commit", "dirty", "formal_tree_sha256",
                 "toolchain", "sandbox", "paranoid", "host", "job_id", "theorems",
                 "log", "log_sha256")
CERT_OPTIONAL = ("paranoid_source", "domain", "tier")
CERT_NAME_RE = re.compile(r"(\d{8}T\d{6}Z)-([0-9a-f]{8})")


def validate_certificate(obj, where, issues, root, stem):
    if not check_keys(obj, CERT_REQUIRED, CERT_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    _enum(obj, "result", ("pass", "fail"), where, issues)
    _enum(obj, "sandbox", ("bubblewrap", "unsandboxed"), where, issues)
    _enum(obj, "paranoid_source", ("log", "declared"), where, issues, required=False)
    _enum(obj, "tier", ("A", "B"), where, issues, required=False)
    domain = obj.get("domain")
    if domain is not None and (not isinstance(domain, str) or not DOMAIN_RE.fullmatch(domain)):
        issues.error(where, "'domain' must be 'domains/<name>' or 'formal'")
    for key in ("dirty", "paranoid"):
        if not isinstance(obj.get(key), bool):
            issues.error(where, "'%s' must be true or false" % key)
    if parse_ts(obj.get("created")) is None:
        issues.error(where, "'created' must be a UTC timestamp")
    if not isinstance(obj.get("commit"), str) or not COMMIT_RE.fullmatch(obj.get("commit") or ""):
        issues.error(where, "'commit' must be a commit hash or 'unknown'")
    tree = obj.get("formal_tree_sha256")
    if not isinstance(tree, str) or not SHA256_RE.fullmatch(tree):
        issues.error(where, "'formal_tree_sha256' must be a SHA-256")
    else:
        match = CERT_NAME_RE.fullmatch(stem)
        if not match or match.group(2) != tree[:8]:
            issues.error(where, "file name must be <utc>-<first 8 of formal_tree_sha256>.json")
    theorems = obj.get("theorems")
    if not isinstance(theorems, list) or not all(isinstance(t, str) for t in theorems):
        issues.error(where, "'theorems' must be a list of names")
    _text(obj, "toolchain", where, issues, 80, one_line=True)
    _text(obj, "host", where, issues, 80, one_line=True)
    _secrets(obj, where, issues)

    log = obj.get("log")
    problem = rel_path_error(log)
    if problem or not log.startswith("registry/certificates/"):
        issues.error(where, "'log' must be a file under registry/certificates/")
        return
    try:
        with open(os.path.join(root, log), "rb") as handle:
            data = handle.read(SIZE_LIMITS["log"] + 1)
    except OSError:
        issues.error(where, "gate log %s is missing" % log)
        return
    if len(data) > SIZE_LIMITS["log"]:
        issues.error(where, "gate log is too large")
        return
    if sha256_lf(data) != obj.get("log_sha256"):
        issues.error(where, "'log_sha256' does not match the log")
    text = data.decode("utf-8", "replace")
    facts = parse_gate_log(text)
    for key in ("result", "sandbox"):
        if facts[key] != obj.get(key):
            issues.error(where, "'%s' is %r but the log shows %r" % (key, obj.get(key), facts[key]))
    if facts["domain_error"]:
        issues.error(where, "gate log domain binding is invalid: %s" % facts["domain_error"])
    elif facts["domain"] is None and facts["gate_version"] >= 3:
        issues.error(where, "a GATE_SH_VERSION=3 log must print DOMAIN=domains/<name> in step 1b")
    if facts["domain"] is not None and domain is not None and facts["domain"] != domain:
        issues.error(where, "'domain' is %r but the log shows %r" % (domain, facts["domain"]))
    if facts["commit"] is not None and obj.get("commit") != facts["commit"]:
        issues.error(where, "'commit' is %r but the log shows %r" % (obj.get("commit"), facts["commit"]))
    if obj.get("sandbox") == "bubblewrap" and not obj.get("dirty") and not facts["clean_archive"]:
        issues.error(where, "'dirty' is false on a bubblewrap receipt but the log lacks "
                     "'[meta] commit=... source=git-archive'")
    elif facts["source"] is not None and facts["source"] != "git-archive" and not obj.get("dirty"):
        issues.error(where, "'dirty' is false but the log shows source=%r (expected 'git-archive')"
                     % facts["source"])
    if obj.get("paranoid_source") == "log" and not facts["paranoid"]:
        issues.error(where, "'paranoid_source' is 'log' but the log shows no paranoid kernel")

    if facts["tree"] is not None:
        if obj.get("formal_tree_sha256") != facts["tree"]:
            issues.error(where, "'formal_tree_sha256' is not the tree this log tested (%s)"
                         % facts["tree"][:8])
        if theorems != facts["theorems"]:
            issues.error(where, "'theorems' is not the comparator list printed in the log")
    elif LEGACY_UNBOUND_LOGS.get(sha256_lf(data)) != obj.get("formal_tree_sha256"):
        issues.error(where, "the log does not bind this tree: it needs the FORMAL_TREE_SHA256 and "
                     "COMPARATOR_THEOREMS lines that gate.sh prints")
    else:
        issues.warn(where, "log predates tree binding; this receipt can only show 'stale'")
    if obj.get("result") == "pass" and isinstance(theorems, list):
        unproved = sorted(set(map(str, theorems)) - set(facts["exported"]))
        if unproved:
            issues.error(where, "%d theorem(s) are not on the log's 'Exporting ... from Solution' "
                         "line, e.g. %s" % (len(unproved), unproved[0]))
    for name in scan_secrets(text):
        if name != "internal-ip":
            issues.error(where, "gate log contains a possible secret (%s)" % name)
    return facts


CITATION_REQUIRED = ("schema", "bibkey", "checked", "identifier", "claimed", "found",
                     "verdict", "mismatches", "flags", "bib_files")
CITATION_OPTIONAL = ("title_similarity",)


def validate_citation(obj, where, issues, stem):
    if not check_keys(obj, CITATION_REQUIRED, CITATION_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    key = obj.get("bibkey")
    if not isinstance(key, str) or safe_bibkey(key) != stem:
        issues.error(where, "'bibkey' does not match the file name")
    _enum(obj, "verdict", VERDICTS, where, issues)
    if parse_ts(obj.get("checked")) is None:
        issues.error(where, "'checked' must be a UTC timestamp")
    for name in ("mismatches", "flags", "bib_files"):
        if not isinstance(obj.get(name), list):
            issues.error(where, "'%s' must be a list" % name)
    _secrets(obj, where, issues)


RUN_REQUIRED = ("schema", "run_id", "item", "command", "script_sha256", "repo", "commit",
                "dirty", "host", "settings", "metrics")
RUN_OPTIONAL = ("gpu", "log", "log_sha256", "created")


def validate_run(obj, where, issues, expect_item, stem):
    if not check_keys(obj, RUN_REQUIRED, RUN_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    if obj.get("run_id") != stem or not RUN_ID_RE.fullmatch(stem):
        issues.error(where, "'run_id' must be <YYYYMMDDTHHMMZ>-<slug> and match the file name")
    if obj.get("item") != expect_item:
        issues.error(where, "'item' does not match the directory")
    if not isinstance(obj.get("command"), list) or not obj.get("command"):
        issues.error(where, "'command' must be a non-empty list")
    if not isinstance(obj.get("dirty"), bool):
        issues.error(where, "'dirty' must be true or false")
    if not isinstance(obj.get("commit"), str) or not COMMIT_RE.fullmatch(obj.get("commit") or ""):
        issues.error(where, "'commit' must be a commit hash")
    if not isinstance(obj.get("script_sha256"), str) or not SHA256_RE.fullmatch(
            obj.get("script_sha256") or ""):
        issues.error(where, "'script_sha256' must be a SHA-256")
    for key in ("settings", "metrics"):
        if not isinstance(obj.get(key), dict):
            issues.error(where, "'%s' must be an object" % key)
    _secrets(obj, where, issues)


LEDGER_REQUIRED = ("schema", "item", "round", "findings")
LEDGER_OPTIONAL = ("referee", "date", "packet_sha256", "source", "source_sha256",
                   "recommendation", "inputs", "external_inputs")
FINDING_REQUIRED = ("id", "severity", "finding", "evidence", "state")
FINDING_OPTIONAL = ("title", "location", "required", "claim", "source_line", "response",
                    "verified_by", "filed_severity", "downgrade_reason", "duplicate_of",
                    "closes_when", "waiver")


def validate_ledger(obj, where, issues, expect_item, expect_round):
    if not check_keys(obj, LEDGER_REQUIRED, LEDGER_OPTIONAL, where, issues):
        return
    _schema(obj, where, issues)
    if obj.get("item") != expect_item:
        issues.error(where, "'item' does not match the directory")
    if obj.get("round") != expect_round:
        issues.error(where, "'round' does not match the directory")
    _text(obj, "referee", where, issues, 80, required=False, one_line=True)
    if "date" in obj and not DATE_RE.fullmatch(str(obj["date"])):
        issues.error(where, "'date' must be YYYY-MM-DD")
    if "packet_sha256" in obj and not SHA256_RE.fullmatch(str(obj["packet_sha256"])):
        issues.error(where, "'packet_sha256' must be a SHA-256")
    hashed = list(obj.get("inputs") or [])
    if "source" in obj:
        hashed.append({"path": obj.get("source"), "sha256": obj.get("source_sha256")})
    for entry in hashed:
        if check_keys(entry, ("path", "sha256"), (), where + " inputs", issues):
            if rel_path_error(entry.get("path")):
                issues.error(where, "input path " + rel_path_error(entry.get("path")))
            if not isinstance(entry.get("sha256"), str) or not SHA256_RE.fullmatch(entry["sha256"] or ""):
                issues.error(where, "input 'sha256' must be a SHA-256")
    for entry in obj.get("external_inputs") or []:
        check_keys(entry, ("repo", "commit", "path"), ("dirty",), where + " external_inputs", issues)
    findings = obj.get("findings")
    if not isinstance(findings, list):
        issues.error(where, "'findings' must be a list")
        return
    seen = set()
    for finding in findings:
        if not check_keys(finding, FINDING_REQUIRED, FINDING_OPTIONAL, where + " finding", issues):
            continue
        fid = finding.get("id")
        spot = "%s %s" % (where, fid)
        if not isinstance(fid, str) or not FINDING_ID_RE.fullmatch(fid):
            issues.error(spot, "'id' must look like B1, M3 or R1-B1")
        elif fid in seen:
            issues.error(spot, "duplicate finding id")
        seen.add(fid)
        _enum(finding, "severity", SEVERITIES, spot, issues)
        _enum(finding, "state", FINDING_STATES, spot, issues)
        _text(finding, "title", spot, issues, 300, required=False, one_line=True)
        _text(finding, "finding", spot, issues, 4000)
        _text(finding, "location", spot, issues, 600, required=False)
        _text(finding, "required", spot, issues, 2000, required=False)
        _locator_list(finding.get("evidence"), spot, issues)
        if "filed_severity" in finding:
            _enum(finding, "filed_severity", SEVERITIES, spot, issues)
            if finding["filed_severity"] != finding.get("severity") and not finding.get("downgrade_reason"):
                issues.error(spot, "a changed severity needs 'downgrade_reason'")
        if finding.get("severity") in ("blocker", "major") and not (
                finding.get("evidence") or finding.get("location")):
            issues.error(spot, "a blocker or major needs evidence or a location")
        response = finding_response(finding)
        if response is not None and check_keys(response, ("type", "by", "text"), ("evidence",),
                                               spot + " response", issues):
            _enum(response, "type", RESPONSE_TYPES, spot, issues)
            _locator_list(response.get("evidence"), spot, issues)
        waiver = finding.get("waiver")
        if waiver is not None and check_keys(waiver, ("by", "reason", "event"), (),
                                             spot + " waiver", issues):
            _text(waiver, "reason", spot, issues, 600)
        state, verifier = finding.get("state"), finding.get("verified_by")
        if state == "verified":
            if not verifier or not isinstance(response, dict):
                issues.error(spot, "'verified' needs a response and 'verified_by'")
            elif verifier == response.get("by"):
                issues.error(spot, "authors cannot verify their own response")
            elif response.get("type") == "defer":
                issues.error(spot, "a deferred finding stays open")
        elif state in ("addressed", "rejected-response") and response is None:
            issues.error(spot, "state %r needs a response" % state)
    _secrets(obj, where, issues)


def finding_response(finding):
    """The author response, or None; the template's all-null block means none."""
    response = finding.get("response")
    if isinstance(response, dict) and not any(response.values()):
        return None
    return response


def finding_is_open(finding):
    return finding["state"] != "verified"


NOVELTY_REQUIRED = ("schema", "item", "date", "proposed_class", "search_log", "nearest",
                    "not_searched")


def validate_novelty(obj, where, issues, stem):
    if not check_keys(obj, NOVELTY_REQUIRED, (), where, issues):
        return
    _schema(obj, where, issues)
    if obj.get("item") != stem:
        issues.error(where, "'item' does not match the file name")
    _enum(obj, "proposed_class", NOVELTY_CLASSES, where, issues)
    for key in ("search_log", "nearest", "not_searched"):
        if not isinstance(obj.get(key), list) or not obj.get(key):
            issues.error(where, "'%s' must be a non-empty list" % key)
    if isinstance(obj.get("nearest"), list) and len(obj["nearest"]) < 3:
        issues.error(where, "'nearest' needs at least 3 prior works")
    _secrets(obj, where, issues)


# --------------------------------------------------------------------------
# Loading
# --------------------------------------------------------------------------

# --------------------------------------------------------------------------
# Campaign Ledger (registry/campaign_ledger.json): one record per campaign, with denominators,
# so negative results (DROP / REFUTED / FAIL) are first-class public output.
# --------------------------------------------------------------------------

CAMPAIGN_LEDGER_FILE = "registry/campaign_ledger.json"
CAMPAIGN_LEDGER_REQUIRED = ("schema", "ledger_id", "updated", "scope", "campaigns")
CAMPAIGN_LEDGER_OPTIONAL = ("notes",)
CAMPAIGN_REQUIRED = ("id", "title", "lane", "status", "date", "visibility", "denominators", "records")
CAMPAIGN_OPTIONAL = ("target", "first_unjustified_step", "evidence", "external", "private_aggregate", "notes")
CAMPAIGN_LANES = ("core", "track1", "track2", "track3", "track1+track2")
CAMPAIGN_STATUSES = ("merged", "open-pr", "staged", "completed", "in-progress")
CAMPAIGN_RECORD_REQUIRED = ("id", "hypothesis", "outcome", "evidence")
CAMPAIGN_RECORD_OPTIONAL = ("notes",)
CAMPAIGN_OUTCOMES = ("SHIP", "SHIP+PROVE", "PARK", "DROP", "REFUTED", "CORRECTED", "CONFIRMED",
                     "FIXED", "OPEN", "DEFERRED", "HUMAN-GATE", "PASS", "FAIL")
CAMPAIGN_ID_RE = re.compile(r"[a-z0-9][a-z0-9-]{2,60}")


def _count(value):
    return type(value) is int and value >= 0


def validate_campaign_ledger(obj, where, issues, root):
    """Validate the public Campaign Ledger. Returns the number of valid campaigns."""
    if not check_keys(obj, CAMPAIGN_LEDGER_REQUIRED, CAMPAIGN_LEDGER_OPTIONAL, where, issues):
        return 0
    _schema(obj, where, issues)
    _text(obj, "ledger_id", where, issues, 80, one_line=True)
    _text(obj, "scope", where, issues, MAX_BODY)
    _text(obj, "notes", where, issues, MAX_BODY, required=False)
    if not isinstance(obj.get("updated"), str) or not DATE_RE.fullmatch(obj.get("updated") or ""):
        issues.error(where, "'updated' must be a YYYY-MM-DD date")
    campaigns = obj.get("campaigns")
    if not isinstance(campaigns, list) or not campaigns:
        issues.error(where, "'campaigns' must be a non-empty list")
        return 0
    seen = set()
    valid = 0
    for idx, camp in enumerate(campaigns):
        cw = "%s campaigns[%d]" % (where, idx)
        before = len(issues.errors)
        if not check_keys(camp, CAMPAIGN_REQUIRED, CAMPAIGN_OPTIONAL, cw, issues):
            continue
        cid = camp.get("id")
        if not isinstance(cid, str) or not CAMPAIGN_ID_RE.fullmatch(cid):
            issues.error(cw, "'id' must be a lowercase slug")
        elif cid in seen:
            issues.error(cw, "duplicate campaign id %r" % cid)
        seen.add(cid)
        _text(camp, "title", cw, issues, MAX_SUMMARY, one_line=True)
        _text(camp, "target", cw, issues, MAX_SUMMARY, required=False, one_line=True)
        _text(camp, "first_unjustified_step", cw, issues, 600, required=False)
        _text(camp, "notes", cw, issues, MAX_BODY, required=False)
        _enum(camp, "lane", CAMPAIGN_LANES, cw, issues)
        _enum(camp, "status", CAMPAIGN_STATUSES, cw, issues)
        if camp.get("visibility") != "public":
            issues.error(cw, "'visibility' must be 'public': private campaigns appear only as a "
                         "'private_aggregate' count labelled non-reproducible")
        if not isinstance(camp.get("date"), str) or not DATE_RE.fullmatch(camp.get("date") or ""):
            issues.error(cw, "'date' must be a YYYY-MM-DD date")
        for path in _evidence_list(camp.get("evidence"), cw, issues):
            if not os.path.exists(os.path.join(root, path)):
                issues.error(cw, "evidence path %s does not exist" % path)
        external = camp.get("external")
        if external is not None and (not isinstance(external, list) or not all(
                isinstance(u, str) and URL_RE.fullmatch(u) for u in external)):
            issues.error(cw, "'external' must be a list of https:// URLs")
        agg = camp.get("private_aggregate")
        if agg is not None:
            if (not isinstance(agg, dict) or set(agg) != {"count", "label"} or not _count(agg.get("count"))
                    or not isinstance(agg.get("label"), str)
                    or "non-reproducible" not in agg["label"].lower()):
                issues.error(cw, "'private_aggregate' must be {count, label} with a label saying "
                             "'non-reproducible'")
        den = camp.get("denominators")
        records = camp.get("records")
        if not isinstance(den, dict) or not _count(den.get("candidates")):
            issues.error(cw, "'denominators' must be an object with a non-negative 'candidates' count")
            den = None
        elif any(not _count(v) for v in den.values()):
            issues.error(cw, "every 'denominators' value must be a non-negative integer")
            den = None
        if not isinstance(records, list):
            issues.error(cw, "'records' must be a list")
            records = []
        outcomes = {}
        for ridx, rec in enumerate(records):
            rw = "%s records[%d]" % (cw, ridx)
            if not check_keys(rec, CAMPAIGN_RECORD_REQUIRED, CAMPAIGN_RECORD_OPTIONAL, rw, issues):
                continue
            _text(rec, "id", rw, issues, 40, one_line=True)
            _text(rec, "hypothesis", rw, issues, 600)
            _text(rec, "evidence", rw, issues, 600)
            _text(rec, "notes", rw, issues, MAX_BODY, required=False)
            _enum(rec, "outcome", CAMPAIGN_OUTCOMES, rw, issues)
            outcomes[rec.get("outcome")] = outcomes.get(rec.get("outcome"), 0) + 1
        if den is not None:
            if len(records) > den["candidates"]:
                issues.error(cw, "%d records exceed the %d declared candidates"
                             % (len(records), den["candidates"]))
            for outcome, n in outcomes.items():
                key = str(outcome).lower()
                if key not in den:
                    if len(den) > 1:
                        issues.error(cw, "%d record(s) carry outcome %r which is absent from outcome denominators"
                                     % (n, key))
                elif den[key] < n:
                    issues.error(cw, "denominator %r is %d but %d records carry that outcome"
                                 % (key, den[key], n))
            split = sum(v for k, v in den.items() if k != "candidates")
            if split and split != den["candidates"]:
                issues.error(cw, "outcome denominators sum to %d, not the %d candidates (no silent "
                             "omissions)" % (split, den["candidates"]))
        _secrets(camp, cw, issues)
        if len(issues.errors) == before:
            valid += 1
    return valid


def _listing(path):
    try:
        with os.scandir(path) as entries:
            return sorted((e.name, e.is_dir()) for e in entries)
    except (FileNotFoundError, NotADirectoryError):
        return []


IO_THREADS = 4


def _read_chunk(paths):
    out = []
    for path in paths:
        try:
            with open(path, "rb") as handle:
                out.append(handle.read(SIZE_LIMITS["ledger"] + 1))
        except OSError:
            out.append(None)
    return out


def read_many(paths):
    if len(paths) < 64:
        return _read_chunk(paths)
    from concurrent.futures import ThreadPoolExecutor
    size = max(1, len(paths) // 64)
    chunks = [paths[i:i + size] for i in range(0, len(paths), size)]
    with ThreadPoolExecutor(max_workers=IO_THREADS) as pool:
        return [data for chunk in pool.map(_read_chunk, chunks) for data in chunk]


class Registry:
    def __init__(self, root):
        self.root = root
        self.issues = Issues()
        self.items = {}
        self.events = {}
        self.certificates = []   # (name, record), oldest first
        self.cert_facts = {}     # name -> parse_gate_log(log)
        self.citations = {}
        self.runs = {}           # run_id -> record
        self.novelty = {}
        self.ledgers = {}        # item -> {round: ledger or None}
        self.campaigns = 0       # valid campaigns in registry/campaign_ledger.json
        self._inside = {}

    def path_exists_inside(self, rel):
        cached = self._inside.get(rel)
        if cached is None:
            full = os.path.join(self.root, rel)
            cached = os.path.isfile(full) or os.path.isdir(full)
            if cached:
                base = os.path.normcase(os.path.realpath(self.root))
                real = os.path.normcase(os.path.realpath(full))
                if not real.startswith(base.rstrip("\\/") + os.sep):
                    self.issues.error(rel, "resolves outside the repository")
                    cached = False
            self._inside[rel] = cached
        return cached


def _parse(data, where, kind, issues):
    if data is None:
        issues.error(where, "cannot read file")
        return None
    if len(data) > SIZE_LIMITS[kind]:
        issues.error(where, "file exceeds the %d byte limit for a %s" % (SIZE_LIMITS[kind], kind))
        return None
    try:
        return load_json_bytes(data)
    except (ValueError, UnicodeDecodeError, RecursionError) as exc:
        issues.error(where, "invalid JSON: %s" % exc)
        return None


def _json_files(directory, where, issues):
    names = []
    for name, is_dir in _listing(directory):
        if is_dir or name == ".gitkeep":
            continue
        if name.endswith(".json"):
            names.append(name)
        elif not (name.endswith(".log") or name == "README.md"):
            issues.error("%s/%s" % (where, name), "unexpected file in the registry")
    return names


def load_registry(root):
    """Read and validate everything under registry/ and reviews/<item>/."""
    reg = Registry(root)
    issues = reg.issues
    base = os.path.join(root, "registry")

    jobs = []
    for name in _json_files(os.path.join(base, "items"), "registry/items", issues):
        rel = "registry/items/" + name
        jobs.append(("item", rel, os.path.join(base, "items", name), name[:-5]))
    for item, is_dir in _listing(os.path.join(base, "events")):
        if not is_dir:
            continue
        folder = os.path.join(base, "events", item)
        for name in _json_files(folder, "registry/events/" + item, issues):
            rel = "registry/events/%s/%s" % (item, name)
            jobs.append(("event", rel, os.path.join(folder, name), (item, name[:-5])))
    for name in _json_files(os.path.join(base, "certificates"), "registry/certificates", issues):
        rel = "registry/certificates/" + name
        jobs.append(("certificate", rel, os.path.join(base, "certificates", name), name[:-5]))
    for name in _json_files(os.path.join(base, "citations"), "registry/citations", issues):
        rel = "registry/citations/" + name
        jobs.append(("citation", rel, os.path.join(base, "citations", name), name[:-5]))
    for name in _json_files(os.path.join(base, "novelty"), "registry/novelty", issues):
        rel = "registry/novelty/" + name
        jobs.append(("novelty", rel, os.path.join(base, "novelty", name), name[:-5]))
    for item, is_dir in _listing(os.path.join(base, "evidence")):
        if not is_dir:
            continue
        folder = os.path.join(base, "evidence", item)
        for name in _json_files(folder, "registry/evidence/" + item, issues):
            rel = "registry/evidence/%s/%s" % (item, name)
            jobs.append(("run", rel, os.path.join(folder, name), (item, name[:-5])))
    for item, is_dir in _listing(os.path.join(root, "reviews")):
        if not is_dir:
            continue
        for round_name, round_is_dir in _listing(os.path.join(root, "reviews", item)):
            match = re.fullmatch(r"round-([1-9]\d?)", round_name)
            if not round_is_dir or not match:
                continue
            number = int(match.group(1))
            reg.ledgers.setdefault(item, {})[number] = None
            path = os.path.join(root, "reviews", item, round_name, "ledger.json")
            if os.path.isfile(path):
                rel = "reviews/%s/%s/ledger.json" % (item, round_name)
                jobs.append(("ledger", rel, path, (item, number)))

    blobs = read_many([job[2] for job in jobs])
    for (kind, where, _path, ctx), data in zip(jobs, blobs):
        obj = _parse(data, where, kind, issues)
        if obj is None:
            continue
        before = len(issues.errors)
        cert_facts = None
        if kind == "item":
            validate_item(obj, where, issues, expect_id=ctx)
        elif kind == "event":
            validate_event(obj, where, issues, expect_item=ctx[0], expect_id=ctx[1])
        elif kind == "certificate":
            cert_facts = validate_certificate(obj, where, issues, root, ctx)
        elif kind == "citation":
            validate_citation(obj, where, issues, ctx)
        elif kind == "run":
            validate_run(obj, where, issues, ctx[0], ctx[1])
        elif kind == "novelty":
            validate_novelty(obj, where, issues, ctx)
        else:
            validate_ledger(obj, where, issues, ctx[0], ctx[1])
        if len(issues.errors) != before:
            continue
        if kind == "item":
            reg.items[ctx] = obj
        elif kind == "event":
            reg.events.setdefault(ctx[0], []).append(obj)
        elif kind == "certificate":
            reg.certificates.append((ctx, obj))
            if cert_facts is not None:
                reg.cert_facts[ctx] = cert_facts
        elif kind == "citation":
            reg.citations[obj["bibkey"]] = obj
        elif kind == "novelty":
            reg.novelty[ctx] = obj
        elif kind == "run":
            if ctx[1] in reg.runs:
                issues.error(where, "run id is used by more than one item")
            reg.runs[ctx[1]] = obj
        else:
            reg.ledgers[ctx[0]][ctx[1]] = obj

    ledger_path = os.path.join(root, *CAMPAIGN_LEDGER_FILE.split("/"))
    if os.path.isfile(ledger_path):
        with open(ledger_path, "rb") as handle:
            obj = _parse(handle.read(), CAMPAIGN_LEDGER_FILE, "campaign_ledger", issues)
        if obj is not None:
            reg.campaigns = validate_campaign_ledger(obj, CAMPAIGN_LEDGER_FILE, issues, root)

    for events in reg.events.values():
        events.sort(key=lambda e: (e["ts"], e["event_id"]))
    reg.certificates.sort(key=lambda c: (c[1]["created"], c[0]))
    _cross_check(reg)
    return reg


def _find_cycle(items):
    colour = {}
    for start in sorted(items):
        if colour.get(start):
            continue
        stack = [(start, iter(items[start].get("uses", [])))]
        colour[start] = 1
        while stack:
            node, children = stack[-1]
            for child in children:
                if child not in items:
                    continue
                if colour.get(child) == 1:
                    path = [n for n, _ in stack]
                    return path[path.index(child):] + [child]
                if not colour.get(child):
                    colour[child] = 1
                    stack.append((child, iter(items[child].get("uses", []))))
                    break
            else:
                colour[node] = 2
                stack.pop()
    return None


def _cross_check(reg):
    issues = reg.issues
    present = {name[:-5] for name, is_dir in _listing(os.path.join(reg.root, "registry", "items"))
               if not is_dir and name.endswith(".json")}
    for item_id, item in sorted(reg.items.items()):
        where = "registry/items/%s.json" % item_id
        for dep in item.get("uses", []):
            if dep not in present:
                issues.error(where, "'uses' names an unknown item %r" % dep)
        for path in item.get("evidence", []):
            if not reg.path_exists_inside(path):
                issues.error(where, "evidence file does not exist: %s" % path)
        record = (item.get("novelty") or {}).get("record")
        if record and not reg.path_exists_inside(record):
            issues.error(where, "novelty record does not exist: %s" % record)
    decl_owners = {}
    for item_id, item in sorted(reg.items.items()):
        for decl in (item.get("lean") or {}).get("declarations") or []:
            prev = decl_owners.get(decl)
            if prev is not None:
                issues.error("registry/items/%s.json" % item_id,
                             "Lean declaration %r is already owned by %s" % (decl, prev))
            else:
                decl_owners[decl] = item_id
    cycle = _find_cycle(reg.items)
    if cycle:
        issues.error("registry/items", "'uses' has a cycle: " + " -> ".join(cycle))
    for item_id, events in sorted(reg.events.items()):
        if item_id not in present and any(e["type"] != "new-item" for e in events):
            issues.error("registry/events/" + item_id, "no such item")
        for event in events:
            for path in event.get("evidence", []):
                if not reg.path_exists_inside(path):
                    issues.warn("registry/events/%s/%s.json" % (item_id, event["event_id"]),
                                "evidence file does not exist: %s" % path)
    for item_id, rounds in sorted(reg.ledgers.items()):
        if item_id not in present:
            issues.error("reviews/" + item_id, "review folder for an unknown item")
        decisions = {e["event_id"] for e in reg.events.get(item_id, [])
                     if e["type"] == "owner-decision"}
        for number, ledger in sorted(rounds.items()):
            for finding in (ledger or {}).get("findings", []):
                if not finding.get("waiver"):
                    continue
                spot = "reviews/%s/round-%d %s" % (item_id, number, finding["id"])
                if finding["waiver"]["event"] not in decisions:
                    issues.error(spot, "a waiver must name an owner-decision event of this item")
                else:
                    issues.warn(spot, "waiver NOT applied (owner approval cannot be verified); "
                                "the finding stays open")
    for item_id in sorted(reg.novelty):
        if item_id not in present:
            issues.error("registry/novelty/" + item_id, "no such item")
    for run in reg.runs.values():
        if run["item"] not in present:
            issues.error("registry/evidence/" + run["item"], "no such item")


# --------------------------------------------------------------------------
# Per-domain formal tree hash
# --------------------------------------------------------------------------

_SKIP_DIRS = {".lake", "build", "__pycache__"}
_SKIP_SUFFIXES = (".olean", ".ilean", ".c", ".pyc", ".log", ".out")


def formal_tree_hash(formal_dir):
    """SHA-256 over (path, LF-normalised content hash) of every non-ignored file.

    Walks only *formal_dir* (e.g. domains/swmm) so each domain hashes independently
    of gate/, gate/runners/, and every other domain. Returns None if missing.
    """
    if not os.path.isdir(formal_dir):
        return None
    entries = []
    for folder, dirs, files in os.walk(formal_dir):
        dirs[:] = sorted(d for d in dirs if d not in _SKIP_DIRS)
        for name in files:
            if not name.endswith(_SKIP_SUFFIXES):
                full = os.path.join(folder, name)
                entries.append((os.path.relpath(full, formal_dir).replace(os.sep, "/"), full))
    entries.sort()
    digest = hashlib.sha256()
    blobs = read_many([full for _, full in entries])
    for (rel, _full), data in zip(entries, blobs):
        if data is None:
            raise OSError("cannot read formal file " + rel)
        if len(data) > SIZE_LIMITS["ledger"]:
            with open(_full, "rb") as handle:
                data = handle.read()
        digest.update(("%s\0%s\n" % (rel, sha256_lf(data))).encode("utf-8"))
    return digest.hexdigest()


def discover_domain_dirs(root):
    """Return sorted list of repo-relative Lean domain roots under domains/ (and formal/ if present)."""
    out = []
    domains_dir = os.path.join(root, "domains")
    for name, is_dir in _listing(domains_dir):
        if not is_dir:
            continue
        full = os.path.join(domains_dir, name)
        if os.path.isfile(os.path.join(full, "lean-toolchain")) or os.path.isfile(
                os.path.join(full, "lakefile.toml")):
            out.append("domains/" + name)
    if os.path.isdir(os.path.join(root, "formal")):
        out.append("formal")
    return out


def domain_tree_hashes(root):
    """Return {domain_rel: sha256} for every Lean domain directory in *root*."""
    return {rel: formal_tree_hash(os.path.join(root, rel)) for rel in discover_domain_dirs(root)}


# --------------------------------------------------------------------------
# Derivation
# --------------------------------------------------------------------------

_STATUS_RANK = {"idea": 0, "grounded": 1, "evidenced": 2, "drafted": 3}
_LEAN_RANK = {"none": 0, "planned": 1, "stated": 2, "spec-audited": 3, "leaf-proved": 4}


def lean_module_rel_path(module_name, domain=None):
    """Repo-relative Lean source path under *domain* (default 'formal') for a module name."""
    if not isinstance(module_name, str) or not DECL_RE.fullmatch(module_name):
        return None
    prefix = (domain or "formal").rstrip("/")
    return prefix + "/" + module_name.replace(".", "/") + ".lean"


def cert_supports_verified(record, facts):
    """True iff *record* and its parsed log *facts* satisfy all kernel-verification rules."""
    if record["result"] != "pass" or record["sandbox"] != "bubblewrap" or record["dirty"]:
        return False
    if not (record["paranoid"] and record.get("paranoid_source") == "log"):
        return False
    if facts is None or not facts.get("clean_archive"):
        return False
    return facts.get("gate_version", 1) >= 2 or bool(facts.get("pristine"))


THIS_REPO = "floodlean"


def _file_hash(path):
    try:
        with open(path, "rb") as handle:
            return sha256_lf(handle.read())
    except OSError:
        return None


def _packet_inputs(packet, round_dir):
    out = []
    claims = packet.get("claims")
    entries = ([claims] if isinstance(claims, dict) else []) + [
        e for key in ("certificates", "runs", "citations") for e in packet.get(key) or []]
    entries += [e for e in packet.get("files") or [] if isinstance(e, dict) and e.get("repo") == THIS_REPO]
    for entry in entries:
        if isinstance(entry, dict) and not rel_path_error(entry.get("path")):
            out.append((entry["path"], None, entry.get("sha256")))
    manuscript = packet.get("manuscript")
    if isinstance(manuscript, dict) and not rel_path_error(manuscript.get("packet_copy")):
        copy = manuscript["packet_copy"]
        out.append((copy, os.path.join(round_dir, copy), manuscript.get("packet_copy_sha256")))
    return out


def review_summary(reg, item_id):
    rounds = reg.ledgers.get(item_id)
    if not rounds:
        return {"state": "none", "round": None, "blockers": 0, "majors": 0, "stale_inputs": []}
    number = max(rounds)
    ledger = rounds[number]
    if ledger is None:
        return {"state": "pending", "round": number, "blockers": 0, "majors": 0, "stale_inputs": []}
    round_dir = os.path.join(reg.root, "reviews", item_id, "round-%d" % number)
    packet_path = os.path.join(round_dir, "packet.json")
    packet, missing_reports = None, []
    if os.path.isfile(packet_path):
        try:
            with open(packet_path, "rb") as handle:
                packet = load_json_bytes(handle.read())
        except (OSError, ValueError):
            packet = None
    if isinstance(packet, dict):
        missing_reports = [r for r in packet.get("required_reports") or []
                           if not os.path.isfile(os.path.join(round_dir, os.path.basename(str(r))))]
    open_findings = [f for f in ledger["findings"] if finding_is_open(f)]
    blockers = sum(f["severity"] == "blocker" for f in open_findings)
    majors = sum(f["severity"] == "major" for f in open_findings)
    hashed = list(ledger.get("inputs") or [])
    if ledger.get("source"):
        hashed.append({"path": ledger["source"], "sha256": ledger["source_sha256"]})
    stale = []
    for entry in hashed:
        if _file_hash(os.path.join(reg.root, entry["path"])) != entry["sha256"]:
            stale.append(entry["path"])
    if ledger.get("packet_sha256") and _file_hash(packet_path) != ledger["packet_sha256"]:
        stale.append("packet.json")
    if isinstance(packet, dict):
        for label, full, expected in _packet_inputs(packet, round_dir):
            if _file_hash(full or os.path.join(reg.root, label)) != expected:
                stale.append(label)
    if missing_reports:
        state = "pending"
    elif stale:
        state = "stale"
    elif blockers:
        state = "reject"
    elif majors:
        state = "conditions"
    else:
        state = "pass"
    return {"state": state, "round": number, "blockers": blockers, "majors": majors,
            "stale_inputs": stale}


def _resolve_item_tree_hash(item, tree_hash):
    """Resolve the current tree hash for *item*'s domain from either a string or {domain: hash} map."""
    if isinstance(tree_hash, dict):
        domain = (item.get("lean") or {}).get("domain") or "formal"
        return tree_hash.get(domain)
    return tree_hash


def lean_summary(reg, item, asserted, tree_hash):
    """(status, provenance, warnings) from verification receipts, falling back to assertions."""
    lean_rec = item.get("lean") or {}
    decls = set(lean_rec.get("declarations") or [])
    item_domain = lean_rec.get("domain")
    cur_hash = _resolve_item_tree_hash(item, tree_hash)
    warnings = []
    # A receipt's domain is its declared 'domain' or, if absent, the domain its log binds (DF-B1),
    # so a receipt without a 'domain' key can never cover an item in a different domain.
    covering = [
        (name, c) for name, c in reg.certificates
        if decls and decls <= set(c["theorems"])
        and (item_domain is None
             or (c.get("domain") or (reg.cert_facts.get(name) or {}).get("domain")) in (None, item_domain))
    ]
    current = [(name, c) for name, c in covering
               if cur_hash is not None and c["formal_tree_sha256"] == cur_hash
               and c["log_sha256"] not in LEGACY_UNBOUND_LOGS]
    if current:
        if current[-1][1]["result"] == "fail":
            warnings.append("the newest gate run on the current domain tree FAILED")
        else:
            passes = [(name, c) for name, c in current if c["result"] == "pass"]
            if any(cert_supports_verified(c, reg.cert_facts.get(name)) for name, c in passes):
                return "kernel-verified", "derived", warnings
            if any(c["sandbox"] == "unsandboxed" for _, c in passes):
                return "gate-passed-unsandboxed", "derived", warnings
            if passes:
                warnings.append("a sandboxed gate pass from a dirty/non-archive tree, without a "
                                "pristine comparator pass (or gate.sh v2 rebuild), or with no "
                                "paranoid kernel in its log is not counted")
    elif any(c["result"] == "pass" for _, c in covering):
        unbound = any(cur_hash is not None and c["formal_tree_sha256"] == cur_hash for _, c in covering)
        domain_label = item_domain or "formal/"
        return "stale", "derived", ["the gate log predates tree binding; re-run the gate" if unbound
                                    else "%s changed since the last gate pass" % domain_label]
    if asserted != "none":
        return asserted, "asserted", warnings
    return "none", "derived", warnings


def _init_ext_ref(ref):
    return {
        "kind": ref["kind"],
        "repo": ref["repo"],
        "number": ref.get("number"),
        "url": ref["url"],
        "base": ref.get("base"),
        "role": ref.get("role"),
        "title": ref.get("title"),
        "stage": "planned" if ref.get("role") == "pr-candidate" else "linked",
        "ci": None,
        "conflict": False,
        "last_ts": None,
        "last_summary": None,
        "provenance": "asserted",
    }


def _apply_pr_action(entry, action, event):
    if action == "planned":
        entry["stage"] = "planned"
        entry["conflict"] = False
    elif action == "opened":
        entry["stage"] = "open"
        entry["conflict"] = False
    elif action == "draft":
        entry["stage"] = "draft"
        entry["conflict"] = False
    elif action == "updated":
        if entry["stage"] in ("linked", "planned"):
            entry["stage"] = "open"
        entry["conflict"] = False
    elif action == "conflict":
        if entry["stage"] in ("linked", "planned"):
            entry["stage"] = "open"
        entry["conflict"] = True
    elif action == "ci-pass":
        entry["ci"] = "pass"
    elif action == "ci-fail":
        entry["ci"] = "fail"
    elif action == "merged":
        entry["stage"] = "merged"
        entry["conflict"] = False
    elif action == "closed":
        entry["stage"] = "closed"
        entry["conflict"] = False
    entry["last_ts"] = event["ts"]
    entry["last_summary"] = event["summary"]


def derive_item(reg, item_id, now, tree_hash):
    """Fold the item's events in (ts, event_id) order. *now* decides claim expiry."""
    item = reg.items[item_id]
    events = reg.events.get(item_id, [])
    review = review_summary(reg, item_id)
    by_id = {e["event_id"]: e for e in events}
    superseded = set()
    supersedes_flags = {}
    for e in events:
        target_id = e.get("supersedes")
        if not target_id:
            continue
        target = by_id.get(target_id)
        if target is None or target is e:
            supersedes_flags[e["event_id"]] = "supersedes unknown event %s; not applied" % target_id
        elif target["agent"] != e["agent"] or target["type"] != e["type"]:
            supersedes_flags[e["event_id"]] = (
                "supersedes ignored: requires same agent (%s) and same type (%s)"
                % (target["agent"], target["type"])
            )
        else:
            superseded.add(target_id)

    milestone, terminal, blocked, claim, lean_asserted = "idea", None, None, None, "none"
    ref_map = {}
    for ref in item.get("external_refs") or []:
        ref_map[ref["url"]] = _init_ext_ref(ref)
    planned_updates = []
    feedback_list = []
    timeline = []

    def displayed():
        if terminal:
            return terminal
        if blocked:
            return "blocked"
        if review["state"] in ("reject", "conditions"):
            return "revising"
        if review["state"] != "none":
            return "in-review"
        return milestone

    for event in events:
        flags = []
        etype, apply_effect = event["type"], True
        if event["event_id"] in supersedes_flags:
            flags.append(supersedes_flags[event["event_id"]])
        if event["event_id"] in superseded:
            flags.append("superseded")
            apply_effect = False
        expected = event.get("expect_status")
        if apply_effect and expected and expected != displayed():
            flags.append("expected status %s but it was %s; state change not applied"
                         % (expected, displayed()))
            apply_effect = False
        if claim and claim["expires"] <= event["ts"]:
            claim = None
        if etype == "owner-decision":
            flags.append("authorship not verified by the builder; no effect, and a waiver "
                         "citing this event is not applied")
        elif apply_effect:
            if etype == "claim":
                if claim and claim["agent"] != event["agent"]:
                    flags.append("already claimed by %s; not applied" % claim["agent"])
                else:
                    claim = {"agent": event["agent"], "expires": event["expires"],
                             "task": event["task"]}
            elif etype == "release":
                if claim and claim["agent"] == event["agent"]:
                    claim = None
                else:
                    flags.append("no claim by this agent to release")
            elif etype == "block":
                blocked = event["summary"]
            elif etype == "unblock":
                blocked = None
            elif etype == "request-status":
                wanted = event.get("requested_status")
                if wanted in ("refuted", "dropped"):
                    terminal = wanted
                elif wanted and _STATUS_RANK[wanted] > _STATUS_RANK[milestone]:
                    milestone = wanted
                lean = event.get("requested_lean")
                if lean:
                    lean_rec = item.get("lean") or {}
                    has_decls = bool(lean_rec.get("declarations"))
                    mod_path = lean_module_rel_path(lean_rec.get("module"), lean_rec.get("domain"))
                    has_module = bool(mod_path)
                    module_exists = bool(mod_path and reg.path_exists_inside(mod_path))
                    if lean == "planned":
                        if not has_module and not has_decls:
                            flags.append("item lists no Lean module; lean request not applied")
                        elif _LEAN_RANK[lean] > _LEAN_RANK[lean_asserted]:
                            lean_asserted = lean
                    elif lean == "stated":
                        if not has_decls and not module_exists:
                            flags.append("Lean module file %s does not exist; "
                                         "lean request 'stated' not applied" % (mod_path or "(none)"))
                        elif _LEAN_RANK[lean] > _LEAN_RANK[lean_asserted]:
                            lean_asserted = lean
                    else:
                        if not has_decls:
                            flags.append("item lists no Lean declarations; lean request not applied")
                        elif _LEAN_RANK[lean] > _LEAN_RANK[lean_asserted]:
                            lean_asserted = lean
            elif etype == "pr-update":
                pr_ref = event.get("pr_ref")
                action = event["pr_action"]
                if pr_ref is not None:
                    if pr_ref["kind"] != "pr" and action in PR_ONLY_ACTIONS:
                        flags.append("pr_action %r is only valid on pull requests, not %s; not applied"
                                     % (action, pr_ref["kind"]))
                    else:
                        entry = ref_map.setdefault(pr_ref["url"], _init_ext_ref(pr_ref))
                        for field in ("base", "role", "title", "number"):
                            if pr_ref.get(field) is not None and entry.get(field) is None:
                                entry[field] = pr_ref[field]
                        _apply_pr_action(entry, action, event)
                elif len(ref_map) == 1:
                    entry = next(iter(ref_map.values()))
                    if entry["kind"] != "pr" and action in PR_ONLY_ACTIONS:
                        flags.append("pr_action %r is only valid on pull requests, not %s; not applied"
                                     % (action, entry["kind"]))
                    else:
                        _apply_pr_action(entry, action, event)
                else:
                    planned_updates.append({
                        "action": action, "ts": event["ts"], "summary": event["summary"],
                    })
            elif etype == "feedback":
                fb = event["feedback"]
                feedback_list.append({
                    "event_id": event["event_id"],
                    "ts": event["ts"],
                    "author": fb["author"],
                    "date": fb["date"],
                    "url": fb["url"],
                    "repo": fb.get("repo"),
                    "number": fb.get("number"),
                    "disposition": fb["disposition"],
                    "summary": event["summary"],
                    "body": event.get("body"),
                })
        timeline.append(dict(event, flags=flags) if flags else event)

    if claim and claim["expires"] <= now:
        claim = None
    status = displayed()
    if status in ("in-review", "revising"):
        provenance = "derived"
    else:
        provenance = "asserted" if status != "idea" else "derived"
    lean_status, lean_provenance, warnings = lean_summary(reg, item, lean_asserted, tree_hash)
    ext_refs = sorted(ref_map.values(),
                      key=lambda r: (r["repo"], r["number"] or 0, r["url"]))
    if not ext_refs and planned_updates:
        last_u = planned_updates[-1]
        ext_refs.append({
            "kind": "pr", "repo": None, "number": None, "url": None,
            "base": None, "role": "pr-candidate", "title": item["title"],
            "stage": "planned" if last_u["action"] == "planned" else last_u["action"],
            "ci": None, "conflict": False,
            "last_ts": last_u["ts"], "last_summary": last_u["summary"],
            "provenance": "asserted",
        })
    has_active_pr = any(
        r["stage"] in ("planned", "open", "draft") or r["conflict"]
        for r in ext_refs if r["kind"] == "pr" or r.get("role") == "pr-candidate"
    )
    done = (status in ("refuted", "dropped", "accepted", "published")
            or (item["kind"] == "thm" and lean_status == "kernel-verified")
            or (item["kind"] == "fix" and status == "evidenced" and not has_active_pr))
    bucket = None
    if not done:
        bucket = "blocked" if status == "blocked" else ("claimed" if claim else "unclaimed")
    return {
        "status": status,
        "provenance": provenance,
        "lean_status": lean_status,
        "lean_provenance": lean_provenance,
        "review": review,
        "blocked_reason": blocked if status == "blocked" else None,
        "claim": claim,
        "task_bucket": bucket,
        "next_gate": None if done else _next_gate(item, status, lean_status, review, ext_refs),
        "warnings": warnings,
        "external_refs": ext_refs,
        "feedback": feedback_list,
        "timeline": timeline,
    }


def _next_gate(item, status, lean_status, review, ext_refs=()):
    if status == "blocked":
        return "unblock"
    if review["state"] == "reject":
        return "close %d blockers and %d majors" % (review["blockers"], review["majors"])
    if review["state"] == "conditions":
        return "close %d majors" % review["majors"]
    if review["state"] == "stale":
        return "re-review: inputs changed"
    if review["state"] == "pending":
        return "file the review ledger"
    if review["state"] == "pass":
        return "owner sign-off"
    kind = item["kind"]
    if kind == "thm":
        return {
            "none": "frozen statement and spec audit",
            "planned": "write Lean module in domain package and freeze statement",
            "stated": "hostile spec audit",
            "spec-audited": "leaf proofs",
            "leaf-proved": "full gate verification receipt",
            "gate-passed-unsandboxed": "sandboxed (bubblewrap) gate verification receipt",
            "stale": "re-run the gate",
        }.get(lean_status, "full gate verification receipt")
    if kind == "fix":
        if any(r.get("conflict") for r in ext_refs):
            return "resolve merge conflict and merge PR"
        if any(r.get("stage") in ("open", "draft") and r.get("kind") == "pr" for r in ext_refs):
            return "review and merge open PR"
        if any(r.get("stage") == "planned" for r in ext_refs):
            return "verify and open PR"
    if kind == "find":
        return "reproduce with a committed script" if status in ("idea", "grounded") else "light referee review"
    if kind == "track":
        return "cross-reconciliation and referee review"
    if kind == "paper":
        return {
            "idea": "ground claims and evidence",
            "grounded": "collect evidence and draft manuscript",
            "evidenced": "draft manuscript",
            "drafted": "referee review",
        }.get(status, "referee review")
    return "evidence" if status in ("idea", "grounded") else "referee review"
