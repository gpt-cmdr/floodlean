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

## What we do not judge

Novelty, importance or elegance. Whether AI wrote it. Who you are or where you work. Whether it disagrees with our own work. Missing optional information.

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
| Off topic | Not posted |

## How the decision is made

Automatic checks must pass on the exact commit. Then two reviewers from different model families each read it in a fresh session. Both must say `POST` with no blocking problem. If they disagree, a third family decides. Every review is published with the work.

**Automatic posting is off** until a trial with planted faults passes. Until then a human posts after the same two reviews.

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
- **Report a problem** with any post: [open a report](https://github.com/gpt-cmdr/floodlean-preprints/issues/new?template=report.yml).
- **Engine maintainers** can reply to any post that names their software. The reply appears beside the post, unedited.
- **Withdraw your own work** at any time by asking on its pull request. Copies made by others cannot be recalled.
