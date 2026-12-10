#!/usr/bin/env python3
"""Turn a gate/gate.sh log into a machine-readable verification receipt.

  gate_certificate.py hash  [--domain domains/swmm]
  gate_certificate.py write --log gate.out [--domain domains/swmm] [--tier A|B] [--commit SHA --clean|--dirty]
  gate_certificate.py check [--domain domains/swmm]

Run 'write' against the exact domain directory the gate tested (--domain or --formal-dir).
The tree hash, theorem list, result, sandbox mode, host and job id come from the log and
cannot be overridden. 'kernel-verified' requires a pass, a bubblewrap sandbox, a paranoid
kernel line in the log, a clean git-archive commit, and a tree hash equal to the current
domain hash; an unsandboxed pass is reported as 'gate-passed-unsandboxed'.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import subprocess
import sys

# Script-dir bootstrap: sibling imports must work under `python -I -B` (isolated mode
# drops the script directory from sys.path).
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import registry_lib as lib
from validate_registry import DEFAULT_ROOT


def git_state(root, target_rel="domains"):
    """(commit, dirty). Unknown state is reported as dirty."""
    def run(*args):
        return subprocess.run(["git", "-C", root] + list(args), capture_output=True,
                              text=True, timeout=120, check=True).stdout.strip()
    try:
        return run("rev-parse", "HEAD"), bool(run("status", "--porcelain", "--", target_rel))
    except (OSError, subprocess.SubprocessError):
        return "unknown", True


def classify(record, current_hash, facts=None):
    if record["result"] != "pass":
        return "failed"
    if (record["formal_tree_sha256"] != current_hash
            or record["log_sha256"] in lib.LEGACY_UNBOUND_LOGS):
        return "stale"
    if record["sandbox"] != "bubblewrap":
        return "gate-passed-unsandboxed"
    if record["dirty"] or (facts is not None and not facts.get("clean_archive")):
        return "gate-passed-dirty-tree (not counted)"
    if not (record["paranoid"] and record.get("paranoid_source") == "log"):
        return "gate-passed-not-paranoid (not counted)"
    if facts is not None and not (facts.get("gate_version", 1) >= 2 or facts.get("pristine")):
        return "gate-passed-no-pristine-pass (not counted)"
    return "kernel-verified"


def build_certificate_record(formal_dir, log_path, commit=None, dirty=None, paranoid=False,
                             now=None, domain=None, tier=None):
    """(stem, record, LF log bytes, facts) for a registry receipt, without writing anything.

    The record carries exactly CERT_REQUIRED plus the optional 'domain', 'tier' and
    'paranoid_source' keys, so it validates under scripts/validate_registry.py once the record and
    its log are committed as registry/certificates/<stem>.{json,log}. The Tier A workflow
    (.github/workflows/verify-domain.yml) calls this function, so CI receipts and locally written
    receipts share one schema (DF-M2).
    """
    with open(log_path, "rb") as handle:
        data = lib.lf(handle.read())
    facts = lib.parse_gate_log(data.decode("utf-8", "replace"))
    if facts.get("domain_error"):
        raise ValueError("gate log domain binding is invalid: " + facts["domain_error"])
    tree = lib.formal_tree_hash(formal_dir)
    if tree is None:
        raise ValueError("no domain directory at " + formal_dir)
    if facts["tree"] is None:
        raise ValueError("the log has no valid FORMAL_TREE_SHA256 / COMPARATOR_THEOREMS lines from "
                         "gate.sh, so it cannot support a verification receipt")
    if facts["tree"] != tree:
        raise ValueError("the log tested domain tree %s but %s hashes to %s"
                         % (facts["tree"][:8], formal_dir, tree[:8]))
    if domain is None:
        domain = facts.get("domain")
    elif facts.get("domain") is not None and facts["domain"] != domain:
        raise ValueError("declared domain %r does not match log domain %r" % (domain, facts["domain"]))
    if facts["commit"] is not None:
        if commit is not None and commit != facts["commit"]:
            raise ValueError("declared commit %r does not match log commit %r"
                             % (commit, facts["commit"]))
        commit = facts["commit"]
    elif commit is None:
        commit = "unknown"
    if facts["sandbox"] == "bubblewrap":
        if dirty is False and not facts["clean_archive"]:
            raise ValueError("cannot record dirty=false for a bubblewrap log without "
                             "'[meta] commit=... source=git-archive'")
        if dirty is None:
            dirty = not facts["clean_archive"]
    elif dirty is None:
        dirty = commit == "unknown" or (facts["source"] is not None and facts["source"] != "git-archive")
    theorems = facts["theorems"]
    with open(os.path.join(formal_dir, "lean-toolchain"), "r", encoding="utf-8") as handle:
        toolchain = handle.read().strip()
    now = now or dt.datetime.now(dt.timezone.utc)
    stem = "%s-%s" % (now.strftime("%Y%m%dT%H%M%SZ"), tree[:8])
    record = {
        "schema": lib.SCHEMA,
        "created": lib.format_ts(now),
        "result": facts["result"],
        "commit": commit,
        "dirty": dirty,
        "formal_tree_sha256": tree,
        "toolchain": toolchain,
        "sandbox": facts["sandbox"],
        "paranoid": facts["paranoid"] or paranoid,
        "host": facts["host"] or "unknown",
        "job_id": facts["job_id"],
        "theorems": theorems,
        "log": "registry/certificates/%s.log" % stem,
        "log_sha256": lib.sha256_lf(data),
    }
    if domain is not None:
        record["domain"] = domain
    if tier is not None:
        record["tier"] = tier
    if record["paranoid"]:
        record["paranoid_source"] = "log" if facts["paranoid"] else "declared"
    leaked = [n for n in lib.scan_secrets(data.decode("utf-8", "replace")) if n != "internal-ip"]
    if leaked:
        raise ValueError("the gate log contains a possible secret: " + ", ".join(leaked))
    return stem, record, data, facts


def write_certificate(root, formal_dir, log_path, commit=None, dirty=None, paranoid=False,
                      now=None, domain=None, tier=None):
    stem, record, data, facts = build_certificate_record(
        formal_dir, log_path, commit=commit, dirty=dirty, paranoid=paranoid,
        now=now, domain=domain, tier=tier)
    folder = os.path.join(root, "registry", "certificates")
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, stem + ".log"), "xb") as handle:
        handle.write(data)
    path = os.path.join(folder, stem + ".json")
    with open(path, "x", encoding="utf-8", newline="\n") as handle:
        handle.write(json.dumps(record, indent=2) + "\n")
    issues = lib.Issues()
    lib.validate_certificate(record, stem + ".json", issues, root, stem)
    if issues.errors:
        os.remove(path)
        os.remove(os.path.join(folder, stem + ".log"))
        raise ValueError("; ".join(issues.errors))
    return path, record, facts


def _resolve_target(root, domain_arg, formal_dir_arg):
    if formal_dir_arg:
        rel = domain_arg
        if rel is None:
            try:
                cand = os.path.relpath(formal_dir_arg, root).replace(os.sep, "/")
                if lib.DOMAIN_RE.fullmatch(cand):
                    rel = cand
            except ValueError:
                pass
        return formal_dir_arg, rel
    if domain_arg:
        norm = domain_arg.replace("\\", "/").strip("/")
        return os.path.join(root, norm), norm
    domains = lib.discover_domain_dirs(root)
    if len(domains) == 1:
        return os.path.join(root, domains[0]), domains[0]
    return os.path.join(root, "formal"), "formal"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("action", choices=("hash", "write", "check"))
    parser.add_argument("--root", default=DEFAULT_ROOT)
    parser.add_argument("--domain", help="domain path relative to root (e.g. domains/swmm)")
    parser.add_argument("--formal-dir", help="explicit path to domain directory")
    parser.add_argument("--tier", choices=("A", "B"), help="verification trust tier (A or B)")
    parser.add_argument("--log", help="gate log (stdout of gate/gate.sh)")
    parser.add_argument("--commit", help="commit of the tested source (default: ask git)")
    state = parser.add_mutually_exclusive_group()
    state.add_argument("--dirty", action="store_true")
    state.add_argument("--clean", action="store_true")
    parser.add_argument("--paranoid", action="store_true",
                        help="record that GATE_PARANOID=1 was set, if the log does not show it")
    args = parser.parse_args(argv)
    formal_dir, domain_rel = _resolve_target(args.root, args.domain, args.formal_dir)

    if args.action == "hash":
        if args.domain or args.formal_dir:
            tree = lib.formal_tree_hash(formal_dir)
            print(tree or "no domain directory")
            return 0 if tree else 1
        hashes = lib.domain_tree_hashes(args.root)
        if not hashes:
            print("no domain directories found")
            return 1
        for rel, digest in sorted(hashes.items()):
            print("%s  %s" % (digest, rel))
        return 0

    if args.action == "check":
        reg = lib.load_registry(args.root)
        for line in reg.issues.errors:
            print("ERROR " + line, file=sys.stderr)
        hashes = lib.domain_tree_hashes(args.root)
        for rel, digest in sorted(hashes.items()):
            print("domain %s: %s" % (rel, digest))
        for name, record in reg.certificates:
            dom = record.get("domain") or domain_rel
            cur = hashes.get(dom) or lib.formal_tree_hash(formal_dir)
            print("%s  %s  domain=%s sandbox=%s paranoid=%s dirty=%s" % (
                name, classify(record, cur, reg.cert_facts.get(name)), dom or "default",
                record["sandbox"], record["paranoid"], record["dirty"]))
        if not reg.certificates:
            print("no verification receipts recorded")
        return 1 if reg.issues.errors else 0

    if not args.log:
        parser.error("write needs --log")
    try:
        with open(args.log, "rb") as handle:
            preview = lib.parse_gate_log(lib.lf(handle.read()).decode("utf-8", "replace"))
    except OSError as exc:
        print("ERROR " + str(exc), file=sys.stderr)
        return 1
    if preview["sandbox"] == "bubblewrap" and (args.dirty or args.clean):
        parser.error("--clean/--dirty cannot be used for bubblewrap logs; "
                     "dirty is derived from the log's [meta] commit=... source=git-archive line")
    commit = args.commit or preview["commit"]
    dirty = None if preview["sandbox"] == "bubblewrap" else (args.dirty if (args.dirty or args.clean) else None)
    if commit is None or (preview["sandbox"] != "bubblewrap" and dirty is None):
        found_commit, found_dirty = git_state(args.root, domain_rel or "domains")
        commit = commit or found_commit
        if preview["sandbox"] != "bubblewrap" and dirty is None:
            dirty = found_dirty
    if preview["sandbox"] != "bubblewrap" and commit == "unknown":
        dirty = True
    try:
        path, record, facts = write_certificate(
            args.root, formal_dir, args.log, commit, dirty, args.paranoid,
            domain=domain_rel, tier=args.tier)
    except (OSError, ValueError, KeyError) as exc:
        print("ERROR " + str(exc), file=sys.stderr)
        return 1
    print(os.path.relpath(path, args.root).replace(os.sep, "/"))
    print("classification: " + classify(record, record["formal_tree_sha256"], facts))
    if facts["missing_steps"]:
        print("log is missing gate steps: " + ", ".join(facts["missing_steps"]))
    return 0 if record["result"] == "pass" else 2


if __name__ == "__main__":
    sys.exit(main())
