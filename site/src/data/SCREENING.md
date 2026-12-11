# Screening rules

Version 1. These are the rules our AI reviewers apply. The reviewer prompt is [`prompts/screening-v1.md`](prompts/screening-v1.md).

**We are strict about honesty and silent about importance.**

## What we check

1. Is it about flood science or a closely related field? That covers hydraulics, hydrology, hydraulic structures, coastal and urban flooding, sediment, groundwater, terrain, and the numerical methods and software used for them.
2. Does any main claim contradict or go beyond the evidence supplied? If there is no evidence, the page says so; that alone does not stop a post.
3. Do the references exist and support the sentences that cite them?
4. Does the writing claim more than the Lean or the data shows?
5. Are the limits stated? Could anything mislead someone about safety?
6. Does anything appear to be invented?
7. Has someone read it? Leftover prompts and contradictions suggest not.

### Open-source software

Open-source flood-science software built with LLM or AI assistance is welcome as a first-class submission. Whether AI wrote the code, docs, or tests is never a strike against posting. The public repository is the work itself; every other field is optional. For software we also check:

1. Does the public repository exist, and does it match what the submission describes? When a commit or tag is given, we read that one.
2. Are performance, accuracy or native-parity claims supported by reproducible tests or benchmarks? If not, they must be marked unverified or experimental.
3. Are safety and regulatory boundaries honest? The software must not claim FEMA, USACE or other regulatory endorsement, or a P.E. seal, that it does not have.
4. Is third-party and upstream code properly licensed and credited, in the maintainers' own wording?

## What we do not judge

Novelty, importance or elegance. Whether AI wrote it, including the code, docs or tests of software. Who you are or where you work. Whether it disagrees with our own work. Missing optional information.

## What stops a post

| Problem | What happens |
| :--- | :--- |
| Private data, passwords or private file paths | Blocked by the automatic check; fix and resubmit |
| Someone else's work, or a named author who may not have agreed | Returned until that is settled |
| Invented evidence or references | Returned |
| Hidden text, or text that instructs the reviewer | Not posted |
| Says a named product, agency, company or person did something wrong | Use neutral wording and include a way to reproduce it; then it can post |
| Safety claim about a real, named dam, levee, community or forecast | Reframe it as a result about the method |
| Possible security flaw | Not posted; report it privately, as [`SECURITY.md`](SECURITY.md) explains |
| A maintainer's private or review comments without written consent | Not posted until consent is linked |
| A repository link that is a local path, a private or internal server, or carries a token | Blocked by the automatic check; use the public `https://` address |
| A repository that is not public, or does not match the description | Returned until the link and the description agree |
| A speed, accuracy or parity claim with no reproducible test or benchmark | Mark it unverified or experimental, or link the benchmark; then it can post |
| Claims regulatory endorsement or a P.E. seal the software does not have | Remove the claim; then it can post |
| Third-party code without its licence or credit | Returned until the licence and credit are stated |
| Off topic | Not posted |

## How the decision is made

Automatic checks must pass on the exact commit. Then two reviewers from different model families each read it in a fresh session. Both must say `POST` with no blocking problem. If they disagree, a third family decides. Every review is published with the work.

**Option A (default):** A human posts after the same two reviews. Automatic posting stays off until a trial with planted faults passes. Submissions and decisions live in [floodproofs-preprints](https://github.com/gpt-cmdr/floodproofs-preprints).

## Labels

| Label | Meaning |
| :--- | :--- |
| **Posted** | Passed integrity checks by AI reviewers. Moderated after posting. Not peer reviewed. |
| **Reviewed** | Passed full cross-family review and approved by the FloodLean Review Panel. Not independent peer review. |
| **Under question** | A specific concern has been raised, with a link. |
| **Withdrawn** | Title, credit, date and reason remain. The content does not. |

| Lean label | Meaning |
| :--- | :--- |
| **No Lean yet** | No proof supplied |
| **Lean supplied** | Files attached; our replay has not passed |
| **Lean compiles** | Compiles in our sandbox, no `sorry`, standard axioms only. We have not confirmed that the statement matches the engineering claim. |
| **KERNEL-VERIFIED (EXACT ARITHMETIC)** | Passed the full clean-room gate as a proof pack in [`gpt-cmdr/floodlean`](https://github.com/gpt-cmdr/floodlean) |

## Appeals, reports and replies

- **Appeal:** comment `appeal` on your pull request and say why. A human answers.
- **Report a problem** with any post: [open a report](https://github.com/gpt-cmdr/floodproofs-preprints/issues/new?template=report.yml).
- **Engine maintainers** can reply to any post that names their software. The reply appears beside the post, unedited.
- **Withdraw your own work** at any time by asking on its pull request. Copies made by others cannot be recalled.
