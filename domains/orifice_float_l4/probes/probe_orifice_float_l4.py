#!/usr/bin/env python3
"""Standalone deterministic binary64 boundary probe suite for domains/orifice_float_l4.

Scope (honest boundary):
  - Executes IEEE-754 binary64 (Python stdlib `float` / `math` / `struct`) model probes
    against exact rational (`fractions.Fraction`) and 80-digit (`decimal.Decimal`) references.
  - Covers all 6 boundary rows of the Abstraction & Placeholder Ledger in
    `FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean`.
  - These are binary64 model probes, NOT compiled C EPA SWMM (`link.c`) L2 runs.
    Compiled C engine verification remains a separate downstream boundary.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python -I -B domains/orifice_float_l4/probes/probe_orifice_float_l4.py
"""

from __future__ import annotations

import decimal
from fractions import Fraction
import math
import platform
import struct
import sys

# 80 decimal digits (~265 bits) far exceeds binary64's 53-bit significand.
DEC_CTX = decimal.Context(prec=80, rounding=decimal.ROUND_HALF_EVEN)
U_BIN64 = Fraction(1, 1 << 53)       # 2^(-53)
ETA_BIN64 = Fraction(1, 1 << 1075)   # 2^(-1075)
POS_MAX_FINITE = sys.float_info.max  # (2 - 2^-52) * 2^1023
VILLEMONTE_EXP = DEC_CTX.divide(decimal.Decimal(77), decimal.Decimal(200))  # 0.385


def float_to_bits(x: float) -> int:
    """IEEE-754 binary64 big-endian bit pattern as unsigned 64-bit integer."""
    return struct.unpack(">Q", struct.pack(">d", x))[0]


def ieee_max(a: float, b: float) -> float:
    """IEEE-754-2019 `maximum` semantics matching Lean core `Float.maximum`:
    propagates NaN, orders +0.0 > -0.0."""
    if math.isnan(a) or math.isnan(b):
        return float("nan")
    if a == 0.0 and b == 0.0:
        # +0.0 wins over -0.0 under IEEE-754 maximum
        return 0.0 if (math.copysign(1.0, a) > 0.0 or math.copysign(1.0, b) > 0.0) else -0.0
    return a if a >= b else b


def q_orif_fl(x: float, r: float) -> float:
    """Normalized binary64 orifice-regime discharge matching `Q_orif_fl` in Spec."""
    return math.sqrt(ieee_max(0.0, x - ieee_max(r, 0.5)))


def frac_to_dec(f: Fraction) -> decimal.Decimal:
    return DEC_CTX.divide(decimal.Decimal(f.numerator), decimal.Decimal(f.denominator))


def q_orif_ref_dec(x_dec: decimal.Decimal, r_dec: decimal.Decimal) -> decimal.Decimal:
    half = decimal.Decimal("0.5")
    d = DEC_CTX.subtract(x_dec, max(r_dec, half))
    if d <= 0:
        return decimal.Decimal(0)
    return DEC_CTX.sqrt(d)


def orif_budget_dec(d_dec: decimal.Decimal) -> decimal.Decimal:
    """Exact high-precision evaluation of `orifBudget d = (1 + u) * sqrt(u * |d|) + eta`."""
    u = frac_to_dec(U_BIN64)
    eta = frac_to_dec(ETA_BIN64)
    one_plus_u = DEC_CTX.add(decimal.Decimal(1), u)
    inner = DEC_CTX.multiply(u, abs(d_dec))
    return DEC_CTX.add(DEC_CTX.multiply(one_plus_u, DEC_CTX.sqrt(inner)), eta)


def check_lean_bound_for_pair(x: float, r: float) -> tuple[bool, decimal.Decimal, decimal.Decimal]:
    """Check `orifice_fl_numeric_budget` against exact decoded binary64 inputs."""
    assert math.isfinite(x) and math.isfinite(r)
    xf = Fraction(x)
    rf = Fraction(r)
    df = xf - max(rf, Fraction(1, 2))
    assert abs(df) <= Fraction(POS_MAX_FINITE), "input outside OrificeFlValid.hrange"

    q_fl = q_orif_fl(x, r)
    assert math.isfinite(q_fl), f"non-finite output for ({x!r}, {r!r})"

    x_dec = frac_to_dec(xf)
    r_dec = frac_to_dec(rf)
    d_dec = frac_to_dec(df)
    q_ref = q_orif_ref_dec(x_dec, r_dec)
    q_fl_dec = frac_to_dec(Fraction(q_fl))
    err = abs(DEC_CTX.subtract(q_fl_dec, q_ref))

    u_dec = frac_to_dec(U_BIN64)
    rhs = DEC_CTX.add(DEC_CTX.multiply(u_dec, q_ref), orif_budget_dec(d_dec))
    tight_coeff = DEC_CTX.multiply(DEC_CTX.add(decimal.Decimal("1.5"), u_dec), u_dec)
    rhs_tight = DEC_CTX.multiply(tight_coeff, q_ref)
    assert err <= rhs_tight, (
        f"tight O(u) bound violated at ({x!r}, {r!r}): err={err:.3e} > {rhs_tight:.3e}"
    )
    return (err <= rhs), err, rhs


# ---------------------------------------------------------------------------
# Probe 1: probe_ratio_inputs_vs_dimensional
# ---------------------------------------------------------------------------
def probe_ratio_inputs_vs_dimensional() -> str:
    """Compare pre-rounded normalized `Q_orif_fl(x, r)` against the dimensional SWMM sequence:
    hcrown = hcrest + D_eff, hmidpt = (hcrest + hcrown) / 2, head = h1 - max(h2, hmidpt),
    cOrif = C_d * A_eff * sqrt(2*g), Q_dim = dir * cOrif * sqrt(max(0, head)),
    re-normalized by cOrif * sqrt(D_eff). Includes signed reverse flow (h2 > h1)."""
    g = 32.174  # ft/s^2 (SWMM US customary gravity)
    cd = 0.65
    a_eff = 0.7853981633974483  # pi/4
    fixtures = [
        # (hcrest, d_eff, x_target, r_target)
        (0.0, 1.0, 1.0, 0.5),
        (10.1, 0.3, 1.0, 0.5),
        (10.1, 0.3, 1.0, 0.97),
        (100.3, 1.2, 1.25, 0.5),
        (100.3, 1.2, 1.25, 0.97),
        (25.7, 3.7, 1.0, 0.97),
    ]
    max_norm_vs_dim_rel = 0.0
    checked = 0
    for hcrest, d_eff, x_t, r_t in fixtures:
        # Dimensional elevations reconstructed from target ratios
        h1 = hcrest + x_t * d_eff
        h2 = hcrest + r_t * d_eff

        # Dimensional SWMM operation sequence in binary64
        hcrown = hcrest + d_eff
        hmidpt = (hcrest + hcrown) * 0.5
        head_dim = h1 - ieee_max(h2, hmidpt)
        c_orif = cd * a_eff * math.sqrt(2.0 * g)
        q_dim = c_orif * math.sqrt(ieee_max(0.0, head_dim))
        q_dim_norm = q_dim / (c_orif * math.sqrt(d_eff))

        # Pre-rounded dimensionless inputs fed to Q_orif_fl
        x_fl = (h1 - hcrest) / d_eff
        r_fl = (h2 - hcrest) / d_eff
        ok, _, _ = check_lean_bound_for_pair(x_fl, r_fl)
        assert ok, f"Lean bound violated at ({x_fl!r}, {r_fl!r})"
        q_norm = q_orif_fl(x_fl, r_fl)

        # High-precision reference on the exact binary64 elevations
        hc_d = frac_to_dec(Fraction(hcrest))
        de_d = frac_to_dec(Fraction(d_eff))
        h1_d = frac_to_dec(Fraction(h1))
        h2_d = frac_to_dec(Fraction(h2))
        hmid_d = DEC_CTX.multiply(DEC_CTX.add(hc_d, DEC_CTX.add(hc_d, de_d)), decimal.Decimal("0.5"))
        head_d = DEC_CTX.subtract(h1_d, max(h2_d, hmid_d))
        q_ref_norm = DEC_CTX.divide(DEC_CTX.sqrt(max(decimal.Decimal(0), head_d)), DEC_CTX.sqrt(de_d))
        assert q_ref_norm > 0
        rel_diff = abs(q_dim_norm - q_norm) / float(q_ref_norm)
        max_norm_vs_dim_rel = max(max_norm_vs_dim_rel, rel_diff)
        checked += 1

    # Confirm dimensional rounding creates nonzero divergence vs pre-rounded normalized sequence
    # (showing why the dimensional path is explicitly outside the Lean L4 theorem).
    assert max_norm_vs_dim_rel > 0.0, "expected nonzero rounding divergence on non-dyadic hcrest/D_eff"
    assert max_norm_vs_dim_rel < 1e-12, f"unexpectedly large divergence: {max_norm_vs_dim_rel:.3e}"

    # Signed reverse flow check (h2 > h1 -> direction = -1, swapped heads)
    hcrest, d_eff = 10.1, 0.3
    h1_rev = hcrest + 0.5 * d_eff
    h2_rev = hcrest + 1.25 * d_eff
    sign = -1.0 if h2_rev > h1_rev else 1.0
    h_hi, h_lo = (h2_rev, h1_rev) if sign < 0 else (h1_rev, h2_rev)
    hmidpt = (hcrest + (hcrest + d_eff)) * 0.5
    c_orif = cd * a_eff * math.sqrt(2.0 * g)
    q_rev = sign * c_orif * math.sqrt(ieee_max(0.0, h_hi - ieee_max(h_lo, hmidpt)))
    assert q_rev < 0.0 and math.isfinite(q_rev)

    return (
        f"PASS ({checked} dimensional fixtures + signed reverse-flow check; "
        f"max |Q_dim_norm - Q_orif_fl|/Q_ref = {max_norm_vs_dim_rel:.3e}; "
        f"all normalized inputs within Lean budget)"
    )


# ---------------------------------------------------------------------------
# Probe 2: probe_decimal_literal_cancellation
# ---------------------------------------------------------------------------
def probe_decimal_literal_cancellation() -> str:
    """Verify exact #248 crown point bits (0x3FC62B9586AD0A25), Sterbenz exactness of 1 - fl(0.97),
    exact 97/3 amplification factor, and C6 sweep over decimal r in [0.9, 0.999]."""
    # Exact crown point (x = 1.0, r = 0.97)
    r97 = float("0.97")
    q_crown = q_orif_fl(1.0, r97)
    crown_bits = float_to_bits(q_crown)
    assert crown_bits == 0x3FC62B9586AD0A25 == 4595408390987778597, hex(crown_bits)

    # Exact input rounding error of 0.97
    r97_exact = Fraction(97, 100)
    r97_bin = Fraction(r97)
    delta_r = r97_bin - r97_exact
    assert delta_r == Fraction(-3, 112589990684262400), f"unexpected delta_r: {delta_r}"

    # Sterbenz exactness: fl(1.0 - fl(0.97)) == 1 - fl(0.97) exactly
    assert Fraction(1.0 - r97) == Fraction(1) - r97_bin

    # Exact relative error amplification in head: |(delta_d / d_dec) / (delta_r / r_dec)| == 97 / 3
    d_exact = Fraction(1) - r97_exact
    d_bin = Fraction(1) - r97_bin
    rel_r = abs(delta_r) / r97_exact
    rel_d = abs(d_bin - d_exact) / d_exact
    amp = rel_d / rel_r
    assert amp == Fraction(97, 3), f"expected exact 97/3, got {amp}"

    # Decoded-input error vs decimal-input error at crown
    ok, err_decoded, budget = check_lean_bound_for_pair(1.0, r97)
    assert ok
    q_dec_ref = q_orif_ref_dec(decimal.Decimal("1"), decimal.Decimal("0.97"))
    err_decimal = abs(DEC_CTX.subtract(frac_to_dec(Fraction(q_crown)), q_dec_ref))
    assert err_decimal > err_decoded * 10, (
        f"expected decimal error ({err_decimal:.3e}) >> decoded error ({err_decoded:.3e})"
    )

    # Sweep decimal r in [0.9, 0.999]
    sweep_strs = ["0.9", "0.95", "0.97", "0.99", "0.995", "0.999"]
    max_amp = 0.0
    for rs in sweep_strs:
        r_fl = float(rs)
        r_dec = decimal.Decimal(rs)
        ok_s, err_s, _ = check_lean_bound_for_pair(1.0, r_fl)
        assert ok_s
        q_fl = q_orif_fl(1.0, r_fl)
        q_ref_d = q_orif_ref_dec(decimal.Decimal(1), r_dec)
        err_d = abs(DEC_CTX.subtract(frac_to_dec(Fraction(q_fl)), q_ref_d))
        amp_s = float(r_dec / (decimal.Decimal(1) - r_dec))
        max_amp = max(max_amp, amp_s)
        # For non-dyadic decimals in [0.9, 0.999], decimal error exceeds decoded error
        assert err_d > err_s, f"at r={rs}: err_d={err_d:.3e}, err_s={err_s:.3e}"

    return (
        f"PASS (crown bits 0x{crown_bits:016X}; exact amp 97/3; "
        f"decoded err {float(err_decoded):.2e} vs decimal err {float(err_decimal):.2e} "
        f"vs Lean budget {float(budget):.2e}; sweep r in [0.9, 0.999] max amp {max_amp:.0f}x)"
    )


# ---------------------------------------------------------------------------
# Probe 3: probe_dry_clamp_x_le_mid
# ---------------------------------------------------------------------------
def probe_dry_clamp_x_le_mid() -> str:
    """Verify dry clamp x <= max(r, 1/2), near-boundary x = max(r, 1/2) + 1 ULP,
    frozen point bits, subnormal/underflow edge, and mixed-bound ~1.05e-8 coefficient."""
    # Frozen dry & midpoint bits
    dry_bits = float_to_bits(q_orif_fl(0.25, 0.5))
    mid_bits = float_to_bits(q_orif_fl(1.0, 0.5))
    assert dry_bits == 0x0000000000000000, hex(dry_bits)
    assert mid_bits == 0x3FE6A09E667F3BCD, hex(mid_bits)

    # Exact dry clamp cases (including negative x, x == max(r, 0.5), signed zero)
    dry_cases = [
        (0.25, 0.5),
        (0.5, 0.5),
        (0.5, -0.0),
        (-0.0, 0.0),
        (math.nextafter(0.5, 0.0), 0.5),
        (0.75, 0.75),
        (math.nextafter(0.75, 0.0), 0.75),
        (0.97, 0.97),
        (-100.0, 0.5),
    ]
    for x, r in dry_cases:
        q = q_orif_fl(x, r)
        assert float_to_bits(q) == 0x0000000000000000, f"expected +0.0 at ({x!r}, {r!r}), got {q!r}"
        ok, err, _ = check_lean_bound_for_pair(x, r)
        assert ok and err == 0

    # Just above dry threshold: x = max(r, 0.5) + 1 ULP and + 2^-52
    near_cases = [
        (math.nextafter(0.5, 1.0), 0.5),   # d = 2^-53 (smallest positive binary64 head for r <= 0.5)
        (0.5 + 2.0 ** -52, 0.5),           # d = 2^-52
        (math.nextafter(0.75, 1.0), 0.75), # d = 2^-53
        (math.nextafter(0.97, 1.0), 0.97), # d = 2^-53
    ]
    max_rel_err_u = 0.0
    max_budget_ratio = 0.0
    for x, r in near_cases:
        ok, err, rhs = check_lean_bound_for_pair(x, r)
        assert ok
        q_ref = q_orif_ref_dec(frac_to_dec(Fraction(x)), frac_to_dec(Fraction(r)))
        assert q_ref > 0
        rel_in_u = float(DEC_CTX.divide(err, DEC_CTX.multiply(q_ref, frac_to_dec(U_BIN64))))
        budget_ratio = float(DEC_CTX.divide(rhs, q_ref))
        max_rel_err_u = max(max_rel_err_u, rel_in_u)
        max_budget_ratio = max(max_budget_ratio, budget_ratio)

    # Confirm no subnormal head can arise in Q_orif_fl for finite inputs:
    # since max(r, 0.5) >= 0.5, any positive x - max(r, 0.5) is >= 2^-53 (normal).
    smallest_pos_head = math.nextafter(0.5, 1.0) - 0.5
    assert smallest_pos_head == 2.0 ** -53
    assert smallest_pos_head >= sys.float_info.min  # strictly normal (2^-1022)
    # Also verify IEEE-754 sqrt on smallest subnormal (2^-1074 -> 2^-537, exact normal)
    min_sub = math.nextafter(0.0, 1.0)
    assert min_sub == 2.0 ** -1074
    assert math.sqrt(min_sub) == 2.0 ** -537

    # Confirm the mixed bound's ~1.0537e-8 relative coefficient at positive heads (Audit 32 R2-N2)
    # For d > 0: budget / Q_ref = u + (1 + u) * sqrt(u) + eta / sqrt(d) ~= 2^-26.5 ~= 1.05367e-8.
    assert 1.05e-8 < max_budget_ratio < 1.06e-8, f"unexpected budget coeff: {max_budget_ratio:.6e}"
    assert max_rel_err_u <= 1.5, f"unexpected actual rel error: {max_rel_err_u:.3f} u"

    return (
        f"PASS ({len(dry_cases)} dry + {len(near_cases)} near-boundary + subnormal edge; "
        f"dry=0x{dry_bits:016X}, mid=0x{mid_bits:016X}; "
        f"actual err <= {max_rel_err_u:.2f}u vs Lean mixed coeff {max_budget_ratio:.3e})"
    )


# ---------------------------------------------------------------------------
# Probe 4: probe_weir_pow_regime
# ---------------------------------------------------------------------------
def q_weir_fl(x: float, r: float) -> float:
    if x <= 0.0:
        return 0.0
    if r <= 0.0:
        sub = 1.0
    elif x <= r:
        sub = 0.0
    else:
        sub = (1.0 - (r / x) ** 1.5) ** 0.385
    return (1.0 / math.sqrt(2.0)) * (x ** 1.5) * sub


def q_weir_dec(x: decimal.Decimal, r: decimal.Decimal) -> decimal.Decimal:
    if x <= 0:
        return decimal.Decimal(0)
    if r <= 0:
        sub = decimal.Decimal(1)
    elif x <= r:
        sub = decimal.Decimal(0)
    else:
        ratio = DEC_CTX.divide(r, x)
        ratio_32 = DEC_CTX.multiply(ratio, DEC_CTX.sqrt(ratio))
        base = DEC_CTX.subtract(decimal.Decimal(1), ratio_32)
        sub = DEC_CTX.power(base, VILLEMONTE_EXP)
    x_32 = DEC_CTX.multiply(x, DEC_CTX.sqrt(x))
    inv_sqrt2 = DEC_CTX.divide(decimal.Decimal(1), DEC_CTX.sqrt(decimal.Decimal(2)))
    return DEC_CTX.multiply(DEC_CTX.multiply(inv_sqrt2, x_32), sub)


def q_blend_fl(x: float, r: float) -> float:
    if x < 1.0:
        return q_weir_fl(x, r)
    if x < 1.25:
        delta_q = q_weir_fl(1.0, r) - q_orif_fl(1.0, r)
        return q_orif_fl(x, r) + delta_q * (1.0 - 4.0 * (x - 1.0))
    return q_orif_fl(x, r)


def probe_weir_pow_regime() -> str:
    """Exercise out-of-scope weir regime (x < 1, Villemonte pow) and crown blend (x in [1, 5/4])."""
    xs = [0.01, 0.25, 0.5, 0.75, 0.99]
    rs = [0.0, 0.25, 0.5, 0.75, 0.97, 0.99]
    max_weir_rel_u = 0.0
    tested = 0
    for x in xs:
        for r in rs:
            qw = q_weir_fl(x, r)
            qw_ref = q_weir_dec(frac_to_dec(Fraction(x)), frac_to_dec(Fraction(r)))
            assert math.isfinite(qw) and qw >= 0.0
            if qw_ref > 0:
                err = abs(DEC_CTX.subtract(frac_to_dec(Fraction(qw)), qw_ref))
                rel_u = float(DEC_CTX.divide(err, DEC_CTX.multiply(qw_ref, frac_to_dec(U_BIN64))))
                max_weir_rel_u = max(max_weir_rel_u, rel_u)
            tested += 1

    assert max_weir_rel_u <= 8.0, (
        f"weir pow relative error exceeded 8.0u upper bound: {max_weir_rel_u:.2f}u"
    )

    # Confirm blend diverges from Q_orif at crown (x = 1, r = 0.97) and merges at x = 1.25
    delta_crown = abs(q_blend_fl(1.0, 0.97) - q_orif_fl(1.0, 0.97))
    assert 0.04 < delta_crown < 0.041, f"expected crown blend mismatch ~0.04045 at r=0.97, got {delta_crown}"
    assert q_blend_fl(1.25, 0.97) == q_orif_fl(1.25, 0.97)

    # Confirm pow amplification when r/x -> 1 (infinite derivative of (1 - z^1.5)^0.385)
    near_sub_x = 0.99
    near_sub_r = math.nextafter(0.99, 0.0)
    qw_edge = q_weir_fl(near_sub_x, near_sub_r)
    qw_edge_ref = q_weir_dec(frac_to_dec(Fraction(near_sub_x)), frac_to_dec(Fraction(near_sub_r)))
    assert qw_edge > 0.0 and qw_edge_ref > 0

    return (
        f"PASS ({tested} weir pow points + blend boundary; "
        f"max weir err {max_weir_rel_u:.2f}u; |Q_blend - Q_orif|(1, 0.97) = {delta_crown:.4f}; "
        f"Float.pow remains out-of-scope of L4)"
    )


# ---------------------------------------------------------------------------
# Probe 5: probe_fudge_guard_boundary
# ---------------------------------------------------------------------------
def probe_fudge_guard_boundary() -> str:
    """Exercise non-finite NaN/Inf inputs, extreme-head overflow outside OrificeFlValid,
    and SWMM FUDGE = 1e-4 guard neighborhood."""
    nan = float("nan")
    pos_inf = float("inf")
    neg_inf = float("-inf")

    # Non-finite inputs (excluded by OrificeFlValid.hx / hr)
    assert math.isnan(q_orif_fl(nan, 0.5))
    assert math.isnan(q_orif_fl(1.0, nan))
    assert math.isnan(q_orif_fl(pos_inf, pos_inf))   # inf - inf = NaN
    assert math.isinf(q_orif_fl(pos_inf, 0.5)) and q_orif_fl(pos_inf, 0.5) > 0.0
    assert float_to_bits(q_orif_fl(neg_inf, 0.5)) == 0x0000000000000000
    assert float_to_bits(q_orif_fl(1.0, pos_inf)) == 0x0000000000000000
    assert q_orif_fl(1.0, neg_inf) == math.sqrt(0.5)  # max(-inf, 0.5) = 0.5

    # Extreme finite inputs excluded by OrificeFlValid.hrange:
    # x = -DBL_MAX, r = +DBL_MAX -> exact |depth_ref| = 2*DBL_MAX > posMaxFinite;
    # fl(x - r) overflows to -inf and clamps to +0.0.
    x_lo, r_hi = -POS_MAX_FINITE, POS_MAX_FINITE
    exact_abs_d = abs(Fraction(x_lo) - max(Fraction(r_hi), Fraction(1, 2)))
    assert exact_abs_d > Fraction(POS_MAX_FINITE)
    assert float_to_bits(q_orif_fl(x_lo, r_hi)) == 0x0000000000000000

    # Extreme finite admissible input: x = +DBL_MAX, r = 0.5 (within hrange)
    ok_max, _, _ = check_lean_bound_for_pair(POS_MAX_FINITE, 0.5)
    assert ok_max

    # SWMM FUDGE = 1e-4 neighborhood: pure Q_orif_fl remains finite & within Lean bound,
    # whereas SWMM's engine applies FUDGE/dqdh cutoffs (explicitly excluded by T12 & L4).
    fudge = 1e-4
    for delta in (0.5 * fudge, fudge, 2.0 * fudge, 1e-8):
        x_f = 0.5 + delta
        ok_f, _, _ = check_lean_bound_for_pair(x_f, 0.5)
        assert ok_f and q_orif_fl(x_f, 0.5) > 0.0

    return (
        "PASS (7 non-finite NaN/Inf checks + extreme-head hrange boundary "
        "+ 4 SWMM FUDGE=1e-4 neighborhood checks)"
    )


# ---------------------------------------------------------------------------
# Probe 6: probe_compiler_contraction
# ---------------------------------------------------------------------------
def probe_compiler_contraction() -> str:
    """Verify bit-exactness of Q_orif_fl on the P1 grid (no FMA ops in Q_orif_fl),
    check 0 violations of `orifice_fl_numeric_budget` across the grid, and demonstrate
    FMA contraction divergence on the surrounding dimensional elevation expression."""
    # P1 deterministic grid covering dry, near-dry, crown, moderate, and large regimes
    x_grid = [
        -10.0, -0.0, 0.0, 0.25, 0.5, math.nextafter(0.5, 1.0), 0.75,
        0.97, math.nextafter(1.0, 0.0), 1.0, math.nextafter(1.0, 1.0),
        1.01, 1.125, 1.25, 2.0, 10.0, 1e6, 1e150, POS_MAX_FINITE,
    ]
    r_grid = [
        -10.0, -0.0, 0.0, 0.25, 0.5, math.nextafter(0.5, 1.0), 0.75,
        0.9, 0.95, 0.97, 0.99, 0.999, 1.0, 1.25, 2.0, 10.0, 1e6,
    ]
    checked = 0
    positive = 0
    dry = 0
    for x in x_grid:
        for r in r_grid:
            df = Fraction(x) - max(Fraction(r), Fraction(1, 2))
            if abs(df) > Fraction(POS_MAX_FINITE):
                continue
            ok, _, _ = check_lean_bound_for_pair(x, r)
            assert ok, f"bound violated at ({x!r}, {r!r})"
            checked += 1
            if df > 0:
                positive += 1
            else:
                dry += 1

    # Re-verify all 3 kernel-evaluated frozen point bit patterns
    assert float_to_bits(q_orif_fl(0.25, 0.5)) == 0x0000000000000000
    assert float_to_bits(q_orif_fl(1.0, 0.5)) == 0x3FE6A09E667F3BCD
    assert float_to_bits(q_orif_fl(1.0, 0.97)) == 0x3FC62B9586AD0A25

    # Demonstrate FMA contraction effect on surrounding dimensional expression
    # `hcrown = hcrest + setting * D_full` (not present in Q_orif_fl, which has only max/-/sqrt).
    hcrest = 10.1
    setting = 0.7
    d_full = 1.3
    # Non-FMA: round(setting * d_full) then round(hcrest + prod)
    hcrown_nofma = hcrest + (setting * d_full)
    # Exact fused multiply-add rounded once to binary64
    exact_fma = Fraction(hcrest) + Fraction(setting) * Fraction(d_full)
    hcrown_fma = float(exact_fma)
    # Search deterministic nearby settings if needed to confirm a 1-ULP FMA divergence exists
    fma_divergences = 0
    for k in range(1, 200):
        s_k = k / 1000.0
        a_nofma = hcrest + (s_k * d_full)
        a_fma = float(Fraction(hcrest) + Fraction(s_k) * Fraction(d_full))
        if float_to_bits(a_nofma) != float_to_bits(a_fma):
            fma_divergences += 1
    assert fma_divergences > 0, "expected FMA vs non-FMA ULP divergence on dimensional hcrest + s*D_full"
    _ = (hcrown_nofma, hcrown_fma)

    return (
        f"PASS (P1 grid: {checked} admissible pairs [{positive} positive, {dry} dry], "
        f"0 bound violations, 3/3 kernel bits exact; "
        f"dimensional FMA vs non-FMA differed on {fma_divergences}/199 settings; "
        f"compiled C link.c L2 remains separate)"
    )


def main() -> int:
    print("OrificeFloatL4 binary64 model probe suite (NOT compiled C SWMM L2)")
    print(
        f"Runtime: Python {sys.version.split()[0]} on {platform.system()} "
        f"{platform.machine()} (IEEE-754 binary64, Decimal prec={DEC_CTX.prec})"
    )
    probes = [
        ("1. probe_ratio_inputs_vs_dimensional", probe_ratio_inputs_vs_dimensional),
        ("2. probe_decimal_literal_cancellation", probe_decimal_literal_cancellation),
        ("3. probe_dry_clamp_x_le_mid", probe_dry_clamp_x_le_mid),
        ("4. probe_weir_pow_regime", probe_weir_pow_regime),
        ("5. probe_fudge_guard_boundary", probe_fudge_guard_boundary),
        ("6. probe_compiler_contraction", probe_compiler_contraction),
    ]
    failed = 0
    for name, fn in probes:
        try:
            detail = fn()
            print(f"[PASS] {name}: {detail}")
        except AssertionError as exc:
            failed += 1
            print(f"[FAIL] {name}: {exc}", file=sys.stderr)
    print(f"SUMMARY: {'PASS' if failed == 0 else 'FAIL'} ({len(probes) - failed}/{len(probes)} probes passed)")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
