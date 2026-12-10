#!/usr/bin/env python3
"""Submit one append-only registry event. One submission = one new file.

No edits, no merges, no git. Safe to run from many agents at once.

  python scripts/submit.py --item thm-swmm-t12-side-orifice --type note \
      --agent contributor --task t1 --summary "Reviewed blend monotonicity" \
      --evidence domains/swmm/README.md
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import secrets
import sys

# Script-dir bootstrap: sibling imports must work under `python -I -B` (isolated mode
# drops the script directory from sys.path).
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import registry_lib as lib
from validate_registry import DEFAULT_ROOT, validate_event_file


def build_event(args, now):
    event = {
        "schema": lib.SCHEMA,
        "item": args.item,
        "type": args.type,
        "agent": args.agent,
        "task": args.task,
        "ts": lib.format_ts(now),
        "summary": args.summary,
    }
    if args.body_file:
        with open(args.body_file, "r", encoding="utf-8") as handle:
            event["body"] = handle.read()
    elif args.body:
        event["body"] = args.body
    if args.evidence:
        event["evidence"] = [p.replace("\\", "/") for p in args.evidence]
    for key in ("expect_status", "requested_status", "requested_lean", "supersedes"):
        value = getattr(args, key)
        if value:
            event[key] = value
    if args.type == "claim":
        event["expires"] = args.expires or lib.format_ts(now + dt.timedelta(hours=args.ttl_hours))
    elif args.expires:
        event["expires"] = args.expires
    if args.item_record:
        with open(args.item_record, "rb") as handle:
            event["item_record"] = lib.load_json_bytes(handle.read())
    if args.pr_action:
        event["pr_action"] = args.pr_action
    if any(getattr(args, k) is not None for k in (
            "pr_kind", "pr_repo", "pr_url", "pr_number", "pr_base", "pr_role", "pr_title")):
        pr_ref = {}
        if args.pr_kind is not None:
            pr_ref["kind"] = args.pr_kind
        if args.pr_repo is not None:
            pr_ref["repo"] = args.pr_repo
        if args.pr_url is not None:
            pr_ref["url"] = args.pr_url
        if args.pr_number is not None:
            pr_ref["number"] = args.pr_number
        if args.pr_base is not None:
            pr_ref["base"] = args.pr_base
        if args.pr_role is not None:
            pr_ref["role"] = args.pr_role
        if args.pr_title is not None:
            pr_ref["title"] = args.pr_title
        event["pr_ref"] = pr_ref
    if any(getattr(args, k) is not None for k in (
            "feedback_author", "feedback_date", "feedback_url",
            "feedback_disposition", "feedback_repo", "feedback_number")):
        fb = {}
        if args.feedback_author is not None:
            fb["author"] = args.feedback_author
        if args.feedback_date is not None:
            fb["date"] = args.feedback_date
        if args.feedback_url is not None:
            fb["url"] = args.feedback_url
        if args.feedback_disposition is not None:
            fb["disposition"] = args.feedback_disposition
        if args.feedback_repo is not None:
            fb["repo"] = args.feedback_repo
        if args.feedback_number is not None:
            fb["number"] = args.feedback_number
        event["feedback"] = fb
    return event


def write_event(root, event):
    """Exclusive create: an existing file is never overwritten."""
    folder = os.path.join(root, "registry", "events", event["item"])
    os.makedirs(folder, exist_ok=True)
    slug = re.sub(r"[^a-z0-9]+", "-", event["agent"].lower()).strip("-")[:40] or "agent"
    stamp = event["ts"].replace("-", "").replace(":", "")
    for _ in range(20):
        event_id = "%s-%s-%s" % (stamp, slug, secrets.token_hex(4))
        event["event_id"] = event_id
        text = json.dumps(event, indent=2, ensure_ascii=False) + "\n"
        path = os.path.join(folder, event_id + ".json")
        try:
            with open(path, "x", encoding="utf-8", newline="\n") as handle:
                handle.write(text)
            return path
        except FileExistsError:
            continue
    raise RuntimeError("could not find an unused event file name")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--item", required=True)
    parser.add_argument("--type", required=True,
                        choices=[t for t in lib.EVENT_TYPES if t != "owner-decision"],
                        help="owner-decision is reserved for human-authored commits")
    parser.add_argument("--agent", required=True)
    parser.add_argument("--task", required=True, help="delegate task id or short task name")
    parser.add_argument("--summary", required=True, help="one line, 200 characters at most")
    parser.add_argument("--body", help="Markdown, 4000 characters at most")
    parser.add_argument("--body-file")
    parser.add_argument("--evidence", nargs="+", action="extend", help="repo-relative paths")
    parser.add_argument("--expect-status", choices=lib.STATUSES,
                        help="status you saw; if stale, the event is kept but changes nothing")
    parser.add_argument("--requested-status", choices=lib.REQUESTABLE_STATUS)
    parser.add_argument("--requested-lean", choices=lib.REQUESTABLE_LEAN)
    parser.add_argument("--expires", help="claim expiry, UTC YYYY-MM-DDTHH:MM:SSZ")
    parser.add_argument("--ttl-hours", type=float, default=24.0, help="claim lifetime (default 24)")
    parser.add_argument("--supersedes", help="event id this one corrects")
    parser.add_argument("--item-record", help="JSON file with the item record, for new-item")
    parser.add_argument("--pr-action", choices=lib.PR_ACTIONS, help="observed PR/issue action for pr-update")
    parser.add_argument("--pr-kind", choices=lib.EXT_REF_KINDS)
    parser.add_argument("--pr-repo", help="owner/name slug for pr-update")
    parser.add_argument("--pr-url", help="https:// URL for pr-update")
    parser.add_argument("--pr-number", type=int, help="PR or issue number for pr-update")
    parser.add_argument("--pr-base", help="base branch for pr-update")
    parser.add_argument("--pr-role", choices=lib.EXT_REF_ROLES)
    parser.add_argument("--pr-title", help="optional short title for pr-update")
    parser.add_argument("--feedback-author", help="maintainer handle for feedback event")
    parser.add_argument("--feedback-date", help="UTC timestamp or YYYY-MM-DD for feedback event")
    parser.add_argument("--feedback-url", help="https:// issue/PR comment URL for feedback event")
    parser.add_argument("--feedback-disposition", choices=lib.FEEDBACK_DISPOSITIONS)
    parser.add_argument("--feedback-repo", help="optional owner/name slug for feedback event")
    parser.add_argument("--feedback-number", type=int, help="optional issue/PR number for feedback event")
    parser.add_argument("--root", default=DEFAULT_ROOT)
    args = parser.parse_args(argv)

    if not lib.ID_RE.fullmatch(args.item):
        parser.error("--item must be <kind>-<slug>")
    exists = os.path.isfile(os.path.join(args.root, "registry", "items", args.item + ".json"))
    if args.type == "new-item":
        if exists:
            parser.error("item %s already exists" % args.item)
    elif not exists:
        parser.error("no such item: %s" % args.item)

    try:
        event = build_event(args, dt.datetime.now(dt.timezone.utc))
    except (OSError, ValueError) as exc:
        print("ERROR " + str(exc), file=sys.stderr)
        return 1

    issues = lib.Issues()
    probe = dict(event, event_id="20000101T000000Z-probe-00000000")
    lib.validate_event(probe, "submission", issues, expect_item=args.item)
    if issues.errors:
        for line in issues.errors:
            print("ERROR " + line, file=sys.stderr)
        return 1

    path = write_event(args.root, event)
    check = validate_event_file(path, args.root)
    if check.errors:
        os.remove(path)
        for line in check.errors:
            print("ERROR " + line, file=sys.stderr)
        return 1
    print(os.path.relpath(path, args.root).replace(os.sep, "/"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
