module

public import Mathlib.Tactic

/-!
# Spec `Labels` (shared flood-source label lattice)

Shared label alphabet for fluvial–pluvial flood-source delineation. Every cell (or dissolved
component) carries one of `unclassified`, `fluvial`, `pluvial`, `ambiguous`. `Label.join`
merges independent pieces of source evidence: `unclassified` is the identity, equal labels are
kept, and any conflict (`fluvial` against `pluvial`, or anything against `ambiguous`) yields
`ambiguous`. This is the order-invariant merge rule of the reference delineation (a cell with
evidence for both sources, or reached by both fronts in the same iteration, is `ambiguous`).
`Label.swap` exchanges `fluvial` and `pluvial` and fixes the other two labels.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Labels`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Four-valued label alphabet; string labels and dissolved-geometry attributes of the reference implementation NOT modelled | abstract-input | Flood-source classification labels (model-level; `HdfFluvialPluvial` public API) | `probe_pf_join_semilattice_exact` (standalone L1 model probe; compiled-engine L2 pending) |
| `ambiguous` as the absorbing conflict label (seed conflict and simultaneous front collision share one rule) | abstract-input | Order-invariant seeding and simultaneous growth rule (model-level) | `probe_pf_join_semilattice_exact` (standalone L1 model probe; compiled-engine L2 pending) |
-/

@[expose] public section

namespace FloodLeanFluvialPluvial

/-- Flood-source label of a cell or dissolved component. -/
inductive Label where
  | unclassified
  | fluvial
  | pluvial
  | ambiguous
  deriving DecidableEq, Repr

namespace Label

/-- Evidence merge: `unclassified` is neutral, equal labels are kept, every conflict is
`ambiguous`. -/
def join : Label → Label → Label
  | unclassified, l => l
  | fluvial, unclassified => fluvial
  | fluvial, fluvial => fluvial
  | pluvial, unclassified => pluvial
  | pluvial, pluvial => pluvial
  | _, _ => ambiguous

/-- Exchange `fluvial` and `pluvial`; `unclassified` and `ambiguous` are fixed. -/
def swap : Label → Label
  | fluvial => pluvial
  | pluvial => fluvial
  | l => l

end Label

end FloodLeanFluvialPluvial
