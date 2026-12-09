module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-! T12 spec `SwmmSideOrifice`: EPA SWMM side-orifice crown transition blend
(blend proposed by `@cbuahin` in a comment on `USEPA/Stormwater-Management-Model#248`,
`src/solver/link.c`). Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanSwmm.SwmmSideOrifice

/-- SWMM Villemonte submergence exponent `0.385 = 77 / 200` (`link.c:1931, 1950`). -/
def villemonteExp : ℝ := 77 / 200

/-- Normalized Villemonte submergence factor for dimensionless upstream head
`x = (h1 - hcrest) / D_eff` and tailwater ratio `r = (h2 - hcrest) / D_eff`. -/
def sub (x r : ℝ) : ℝ :=
  if r ≤ 0 then 1
  else if x ≤ r then 0
  else (1 - (r / x) ^ (3 / 2 : ℝ)) ^ villemonteExp

/-- Normalized side-orifice weir-regime discharge (`x < 1`). -/
def Q_weir (x r : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * x ^ (3 / 2 : ℝ) * sub x r

/-- Normalized side-orifice orifice-regime discharge (`x ≥ 1`). -/
def Q_orif (x r : ℝ) : ℝ :=
  Real.sqrt (max 0 (x - max r (1 / 2)))

/-- Crown mismatch `Q_weir(1, r) - Q_orif(1, r)` between weir and orifice regimes at `x = 1`. -/
def deltaQ (r : ℝ) : ℝ :=
  Q_weir 1 r - Q_orif 1 r

/-- Linearly blended dimensionless side-orifice discharge over fade width `w = 1 / 4`
(`x ∈ [1, 5 / 4]`), matching patched `orifice_getInflow` in `link.c`. -/
def Q_blend (x r : ℝ) : ℝ :=
  if x < 1 then Q_weir x r
  else if x < 5 / 4 then Q_orif x r + deltaQ r * (1 - 4 * (x - 1))
  else Q_orif x r

/-- Exact `r`-derivative of `Q_weir(1, r)` on `(0, 1)`. -/
def dQ_weir_dr_at_one (r : ℝ) : ℝ :=
  -(1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
    (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1)

/-- Exact `r`-derivative of `Q_blend(x, r)` for `x ∈ [1, 5 / 4]` and `r ∈ (0, 1 / 2)`. -/
def dQ_blend_dr_low (x r : ℝ) : ℝ :=
  (1 - 4 * (x - 1)) * dQ_weir_dr_at_one r

/-- Exact `r`-derivative of `Q_blend(x, r)` for `x ∈ [1, 5 / 4]` and `r ∈ (1 / 2, 1)`. -/
def dQ_blend_dr_high (x r : ℝ) : ℝ :=
  -1 / (2 * Real.sqrt (x - r)) +
    (1 - 4 * (x - 1)) * (1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r)

/-- Cubic smoothstep weight `w(t) = (1 - t)^2 * (1 + 2 * t)` on `[0, 1]` (not in the C patch;
`C^1` at the band top `x = 5 / 4` only). -/
def w_smooth (t : ℝ) : ℝ :=
  (1 - t) ^ 2 * (1 + 2 * t)

/-- Smoothstep-blended dimensionless side-orifice discharge over `x ∈ [1, 5 / 4]`. -/
def Q_smooth (x r : ℝ) : ℝ :=
  if x < 1 then Q_weir x r
  else if x < 5 / 4 then Q_orif x r + deltaQ r * w_smooth (4 * (x - 1))
  else Q_orif x r

/-- Exact `x`-derivative of `Q_smooth(x, r)` on `x ∈ (1, 5 / 4)`. -/
def dQ_smooth_dx (x r : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (x - max r (1 / 2))) -
    24 * (4 * (x - 1)) * (1 - 4 * (x - 1)) * deltaQ r

/-- Side-orifice cross-section shape supported by SWMM (`CIRCULAR`, `RECT_CLOSED`). -/
inductive OrificeShape where
  | circular
  | rectClosed
  deriving DecidableEq

/-- Dimensional parameters of an EPA SWMM side orifice (`link.c:1755-1808, 1875-1888`). -/
structure SideOrificeParams where
  shape : OrificeShape
  C_d : ℝ
  A_eff : ℝ
  g : ℝ
  D_full : ℝ
  setting : ℝ
  hcrest : ℝ

/-- Physical validity bundle for a side orifice with positive discharge coefficient, effective
opening area, gravity, full height, and gate setting `s ∈ (0, 1]`. -/
structure SideOrificeParams.Valid (p : SideOrificeParams) : Prop where
  hCd : 0 < p.C_d
  hA : 0 < p.A_eff
  hg : 0 < p.g
  hD : 0 < p.D_full
  hs_pos : 0 < p.setting
  hs_le : p.setting ≤ 1

/-- Effective opening height `D_eff = setting * D_full` (`link.c:1756, 1910`). -/
def SideOrificeParams.D_eff (p : SideOrificeParams) : ℝ :=
  p.setting * p.D_full

/-- Crown elevation `hcrown = hcrest + D_eff` (`link.c:1876`). -/
def SideOrificeParams.hcrown (p : SideOrificeParams) : ℝ :=
  p.hcrest + p.D_eff

/-- Midpoint elevation `hmidpt = (hcrest + hcrown) / 2` (`link.c:1877`). -/
def SideOrificeParams.hmidpt (p : SideOrificeParams) : ℝ :=
  (p.hcrest + p.hcrown) / 2

/-- Orifice discharge coefficient `cOrif = C_d * A_eff * sqrt(2 * g)` (`link.c:1757-1758`). -/
def SideOrificeParams.cOrif (p : SideOrificeParams) : ℝ :=
  p.C_d * p.A_eff * Real.sqrt (2 * p.g)

/-- Equivalent weir discharge coefficient `cWeir = cOrif * sqrt(D_eff / 2)` (`link.c:1761, 1803, 1807`). -/
def SideOrificeParams.cWeir (p : SideOrificeParams) : ℝ :=
  p.cOrif * Real.sqrt (p.D_eff / 2)

/-- Crown-transition fade width `blendSpan = (1 / 4) * D_eff` (`link.c:1938`). -/
def SideOrificeParams.blendSpan (p : SideOrificeParams) : ℝ :=
  (1 / 4) * p.D_eff

/-- Dimensional weir-regime discharge (`link.c:1925-1932, 1998`). -/
def Q_weir_dim (p : SideOrificeParams) (h1 h2 : ℝ) : ℝ :=
  p.cWeir * ((h1 - p.hcrest) / p.D_eff) ^ (3 / 2 : ℝ) *
    sub ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff)

/-- Dimensional orifice-regime discharge (`link.c:1886-1887, 2005`). -/
def Q_orif_dim (p : SideOrificeParams) (h1 h2 : ℝ) : ℝ :=
  p.cOrif * Real.sqrt (max 0 (h1 - max h2 p.hmidpt))

/-- Dimensional crown mismatch `Q_weir_dim(hcrown, h2) - Q_orif_dim(hcrown, h2)`. -/
def deltaQ_dim (p : SideOrificeParams) (h2 : ℝ) : ℝ :=
  Q_weir_dim p p.hcrown h2 - Q_orif_dim p p.hcrown h2

/-- Dimensional blended side-orifice discharge (`link.c:1935-1965`). -/
def Q_blend_dim (p : SideOrificeParams) (h1 h2 : ℝ) : ℝ :=
  if h1 < p.hcrown then Q_weir_dim p h1 h2
  else if h1 < p.hcrown + p.blendSpan then
    Q_orif_dim p h1 h2 + deltaQ_dim p h2 * (1 - (h1 - p.hcrown) / p.blendSpan)
  else Q_orif_dim p h1 h2

/-- SWMM stored `Link[j].dqdh` derivative summed into the node surcharge denominator
`Xnode[i].sumdqdh` (`dynwave.c:579-588, 724-729`) inside the blend band (`link.c:1962, 2006`). -/
def dqdh_blend_dim (p : SideOrificeParams) (h1 h2 : ℝ) : ℝ :=
  p.cOrif / (2 * Real.sqrt (h1 - max h2 p.hmidpt)) - deltaQ_dim p h2 / p.blendSpan

end FloodLeanSwmm.SwmmSideOrifice
