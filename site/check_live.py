#!/usr/bin/env python3
"""After a deployment: every sitemap URL must answer 200, with the strict security policy. Standard library only.

  python -I -B site/check_live.py [https://floodlean.com]
"""

from __future__ import annotations

import re
import sys
import urllib.error
import urllib.request


def get(url: str) -> tuple[int, str, str]:
    req = urllib.request.Request(url, headers={"User-Agent": "floodlean-live-check", "Cache-Control": "no-cache"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            return r.status, r.headers.get("Content-Security-Policy", ""), r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.headers.get("Content-Security-Policy", ""), ""


def main() -> int:
    if "--help" in sys.argv[1:]:
        print(__doc__)
        return 0
    site = (sys.argv[1] if len(sys.argv) > 1 else "https://floodlean.com").rstrip("/")
    bad = 0
    status, _, sitemap = get(site + "/sitemap.xml")
    urls = re.findall(r"<loc>([^<]+)</loc>", sitemap)
    if status != 200 or not urls:
        print("FAIL sitemap.xml: %s" % status)
        return 1
    for url in urls + [site + "/llms.txt", site + "/feeds/hub.json"]:
        status, policy, _ = get(url)
        ok = status == 200 and "default-src 'none'" in policy and "unsafe" not in policy
        bad += not ok
        print("%s %s %s" % ("ok  " if ok else "FAIL", status, url))
    for path in ("/no-such-page", "/_headers"):
        status, _, _ = get(site + path)
        bad += status != 404
        print("%s %s %s (must be 404)" % ("ok  " if status == 404 else "FAIL", status, path))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
