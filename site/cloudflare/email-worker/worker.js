/**
 * Cloudflare Email Worker for submit@floodproofs.com.
 *
 * Forwards incoming email submissions to the configured steward inbox (env.FORWARD_TO,
 * stored as a Cloudflare Worker secret and never committed to git) while attaching
 * custom triage headers so mail filters can label and prioritize submissions reliably.
 *
 * Note: Cloudflare Email Routing preserves DKIM by keeping original signed headers
 * intact and allowing custom X-* headers passed to message.forward(to, headers).
 */
export default {
  async email(message, env, ctx) {
    const destination = (env.FORWARD_TO || "").trim();
    if (!destination) {
      message.setReject("Submission forwarding address is not configured.");
      return;
    }

    const expectedTo = (env.EXPECTED_TO || "submit@floodproofs.com").trim().toLowerCase();
    const rcpt = (message.to || "").trim().toLowerCase();
    if (rcpt !== expectedTo) {
      message.setReject("Unknown recipient.");
      return;
    }

    const headers = new Headers();
    headers.set("X-FloodProofs-Channel", "email-submission");
    headers.set("X-FloodProofs-Recipient", expectedTo);
    headers.set("X-FloodProofs-Envelope-From", (message.from || "unknown").slice(0, 254));
    headers.set("X-FloodProofs-Received-UTC", new Date().toISOString());

    await message.forward(destination, headers);
  },
};
