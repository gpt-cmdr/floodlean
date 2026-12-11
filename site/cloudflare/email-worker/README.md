# Cloudflare Email Routing Worker (`submit@floodproofs.com`)

This zero-dependency Cloudflare Email Worker forwards mail sent to `submit@floodproofs.com` to a verified steward inbox while attaching triage headers for automatic inbox filtering:

- `X-FloodProofs-Channel: email-submission`
- `X-FloodProofs-Recipient: submit@floodproofs.com`
- `X-FloodProofs-Envelope-From: <sender>`
- `X-FloodProofs-Received-UTC: <ISO-8601 UTC>`

No personal email address is stored in git; the destination inbox lives strictly in Cloudflare Worker secret `FORWARD_TO`.

## One-Time Setup (Cloudflare Dashboard + Wrangler)

1. **Enable Email Routing on `floodproofs.com`:**
   - Open Cloudflare Dashboard → `floodproofs.com` → **Email** → **Email Routing** → **Get started**.
   - Add and verify your destination inbox under **Destination addresses**.
   - Click **Add records and enable** so Cloudflare creates the required `MX` and `SPF` DNS records automatically.
2. **Deploy the Email Worker & set secret `FORWARD_TO`:**
   ```bash
   cd site/cloudflare/email-worker
   npx wrangler deploy --name floodproofs-submit-email --compatibility-date 2026-12-01 worker.js
   npx wrangler secret put FORWARD_TO --name floodproofs-submit-email
   ```
3. **Bind `submit@floodproofs.com` to the Worker:**
   - Cloudflare Dashboard → `floodproofs.com` → **Email** → **Email Routing** → **Routing rules** → **Create address**.
   - Custom address: `submit@floodproofs.com` → Action: **Send to a Worker** → `floodproofs-submit-email`.
4. **Filter in Gmail / Outlook / Fastmail:**
   - **Gmail:** filter on `to:submit@floodproofs.com` (Gmail search/filters match `To:`/`Delivered-To:`, not arbitrary custom `X-*` headers) to auto-label `[FloodProofs Submission]` and star incoming submissions.
   - **Outlook / Fastmail / Sieve:** match either `to:submit@floodproofs.com` or the custom header `X-FloodProofs-Channel: email-submission`.
