# FloodProofs

[FloodProofs](https://floodproofs.com/), formerly FloodLean (floodlean.com), is a static site with no dependencies, no external assets and a strict content security policy.

```bash
cd site
PYTHONDONTWRITEBYTECODE=1 python -I -B build_site.py      # src/ -> dist/
PYTHONDONTWRITEBYTECODE=1 python -I -B verify_site.py     # links, policy, locked wording, forbidden text, feeds
PYTHONDONTWRITEBYTECODE=1 python -I -B ../scripts/leak_scan.py --root dist
```

`dist/` is not committed here. A maintainer publishes it as a single commit on the `site` branch, and the web host serves that branch.

**Before publishing,** run `verify_site.py --require-private` with `FLOODLEAN_PRIVATE_DENYLIST` set. That file holds names that must not appear on the site and must not be listed in this repository. **After publishing,** run `PYTHONDONTWRITEBYTECODE=1 python -I -B check_live.py`. It checks `https://floodproofs.com` by default. After the forwarding rules are active, add `--check-redirects` to verify that `floodlean.com`, `floodsciencepapers.com` and `floodscienceproofs.com` each return a 301 or 308 directly to the canonical home page.

## Where things are

| Change this | To update |
| :--- | :--- |
| `ITEMS`, `STATS`, `PACKS` in `build_site.py` | The shelf, counters, `llms.txt` and `feeds/hub.json`, together |
| `AGENT_PROMPT` in `build_site.py` | The submission prompt. Keep its submission instructions aligned with the `floodlean-preprints` README. |
| `SOFTWARE_PROMPT` in `build_site.py` | The open-source project prompt (LLM-assisted welcome). Keep its submission instructions aligned with the `floodlean-preprints` README. |
| `src/data/SCREENING.md` | Nothing here. Copy it from [`floodlean-preprints`](https://github.com/gpt-cmdr/floodlean-preprints/blob/main/SCREENING.md), which is the original. |
| `src/data/campaign_ledger.json` | A snapshot of `registry/campaign_ledger.json`; it differs only as `site_snapshot_note` says |

Submitted work lives in [`floodlean-preprints`](https://github.com/gpt-cmdr/floodlean-preprints), not here.
