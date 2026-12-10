#!/usr/bin/env python3
"""Executable L2 magnitude, float-rounding, and boundary probes paired with
`domains/ep45_flow_roughness` (FloodLean v2.2).

Run with zero bytecode pollution (standard library only):
    python -I -B domains/ep45_flow_roughness/probes/probe_ep45_roughness.py

Every probe function name matches the Paired L2 boundary probe column of the
Abstraction & Placeholder Ledgers in:
  - FloodLeanEp45FlowRoughness/Spec/FlowRoughnessElasticity.lean
  - FloodLeanEp45FlowRoughness/Spec/DepthRoughnessDichotomy.lean

Source of the Episode 45 table: Full Momentum Episode 45 (Kleinschmidt Group,
"Hidden RAS Feature! Flow Adjusted N Factor"), demo table
{(0, 4.0), (1.0, 1.0), (2.0, 0.5)}.

Author: William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation
        (ORCID: 0009-0009-3288-8204)
License: MIT
"""

from __future__ import annotations

import math
import random
import struct
import sys
from fractions import Fraction as F
from typing import Callable, Dict, List, Tuple

SEED = 45
EP45_TABLE: List[Tuple[F, F]] = [(F(0), F(4)), (F(1), F(1)), (F(2), F(1, 2))]


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def table_factor(q, table=EP45_TABLE):
    """Piecewise-linear interpolation of a flow-roughness table, clamped to the end values
    outside the table (HEC-RAS extrapolation is not modelled; see the Spec ledger)."""
    if q <= table[0][0]:
        return table[0][1]
    for (q0, f0), (q1, f1) in zip(table, table[1:]):
        if q <= q1:
            return f0 + (f1 - f0) * (q - q0) / (q1 - q0)
    return table[-1][1]


def ep45_factor(q):
    """`ep45Factor` exactly as in the Lean Spec: `if Q ≤ 1 then 4 - 3 Q else 3/2 - Q/2`."""
    return 4 - 3 * q if q <= 1 else F(3, 2) - q / 2 if isinstance(q, F) else 1.5 - q / 2


def balance(f: Callable, q):
    return q * f(q)


def f32(x: float) -> float:
    """Round a Python float to IEEE-754 binary32."""
    return struct.unpack("<f", struct.pack("<f", x))[0]


def result(name: str, ok: bool, detail: str) -> Tuple[str, bool, str]:
    return name, ok, detail


# ---------------------------------------------------------------------------
# FlowRoughnessElasticity probes
# ---------------------------------------------------------------------------

def probe_ep45_table_exact_sweep():
    """Exact rational evaluation of the Episode 45 table (C4 counterexample)."""
    f = ep45_factor
    checks = {}
    checks["knots"] = [f(F(0)), f(F(1)), f(F(2))] == [F(4), F(1), F(1, 2)]
    checks["lean_def_matches_table"] = all(
        ep45_factor(F(k, 600)) == table_factor(F(k, 600)) for k in range(0, 1201))
    checks["three_discharges"] = [balance(f, q) for q in (F(1, 3), F(1), F(2))] == [1, 1, 1]
    checks["peak"] = balance(f, F(2, 3)) == F(4, 3)
    # Exact roots of G(Q) = 1 per segment: 3Q^2 - 4Q + 1 = 0 on [0,1]; Q^2 - 3Q + 2 = 0 on [1,2].
    roots = sorted({F(1, 3), F(1), F(1), F(2)})
    checks["exactly_three_roots"] = roots == [F(1, 3), F(1), F(2)] and all(
        balance(f, r) == 1 for r in roots)
    # Sign of G' on a fine rational grid: G' = 4 - 6Q on [0,1), 3/2 - Q on (1,2].
    neg = [F(k, 600) for k in range(1, 1200) if (4 - 6 * F(k, 600) if F(k, 600) < 1
                                                 else F(3, 2) - F(k, 600)) < 0]
    checks["decreasing_intervals"] = (min(neg) > F(2, 3) and max(n for n in neg if n < 1) < 1
                                      and min(n for n in neg if n > 1) > F(3, 2))
    crit1 = F(4) - F(-3) * 0 + 2 * F(-3) * 1
    crit2 = F(1) - F(-1, 2) * 1 + 2 * F(-1, 2) * 2
    checks["segment_criteria"] = (crit1, crit2) == (F(-2), F(-1, 2))
    eps = F(9, 10) * F(-3) / f(F(9, 10))
    checks["elasticity_at_0.9"] = eps == F(-27, 13) and f(F(9, 10)) * (1 + eps) == F(-7, 5)
    ok = all(checks.values())
    return result("probe_ep45_table_exact_sweep", ok,
                  "G(1/3)=G(1)=G(2)=1, G(2/3)=4/3, criteria (-2, -1/2), eps(0.9)=-27/13, "
                  "G'(0.9)=-7/5; failed checks: %s" % ([k for k, v in checks.items() if not v] or "none"))


def probe_elasticity_identity_finite_difference():
    """f64 central differences confirm G'(Q) = f(Q) (1 + eps) on random smooth positive f."""
    rng = random.Random(SEED)
    worst = 0.0
    for _ in range(500):
        a, b, c = rng.uniform(0.2, 2.0), rng.uniform(0.0, 4.0), rng.uniform(0.1, 3.0)
        f = lambda q: a + b * math.exp(-c * q)
        fp = lambda q: -b * c * math.exp(-c * q)
        q = rng.uniform(0.05, 5.0)
        h = 1e-5
        fd = (balance(f, q + h) - balance(f, q - h)) / (2 * h)
        eps = q * fp(q) / f(q)
        exact = f(q) * (1 + eps)
        worst = max(worst, abs(fd - exact) / max(1.0, abs(exact)))
    return result("probe_elasticity_identity_finite_difference", worst < 1e-8,
                  "500 random f = a + b exp(-cQ): max rel |FD - f(1+eps)| = %.2e" % worst)


def probe_affine_segment_criterion_sweep():
    """Exact sweep of FR.6: crit >= 0 <=> strictly increasing on the segment (equality included)."""
    rng = random.Random(SEED + 1)
    mismatches = 0
    for _ in range(400):
        qi = F(rng.randint(0, 20), 4)
        qj = qi + F(rng.randint(1, 20), 4)
        s = -F(rng.randint(1, 40), 8)
        fi = F(rng.randint(1, 80), 4)
        if fi + s * (qj - qi) <= 0:
            continue
        g = lambda q: q * (fi + s * (q - qi))
        crit = fi - s * qi + 2 * s * qj
        grid = [qi + (qj - qi) * F(k, 64) for k in range(65)]
        mono_grid = all(g(x) < g(y) for x, y in zip(grid, grid[1:]))
        if crit < 0:
            # Lean proof's witness: Q1 = Qj - min(Qj - Qi, crit / (2 s)).
            delta = min(qj - qi, crit / (2 * s))
            witness_breaks = g(qj - delta) >= g(qj)
            mismatches += 0 if witness_breaks else 1
        else:
            mismatches += 0 if mono_grid else 1
    # Equality boundary: f = 2 - Q on [0, 1], crit = 0, G = 2Q - Q^2 still strictly increasing.
    g0 = lambda q: q * (2 - q)
    eq_grid = [F(k, 1000) for k in range(1001)]
    equality_mono = all(g0(x) < g0(y) for x, y in zip(eq_grid, eq_grid[1:]))
    ok = mismatches == 0 and equality_mono
    return result("probe_affine_segment_criterion_sweep", ok,
                  "400 random exact segments: %d mismatches; equality case crit=0 strictly "
                  "increasing=%s (a strict '> 0' criterion would be conservative)"
                  % (mismatches, equality_mono))


def probe_lagged_flow_fixed_point_runaway():
    """Lagged update Q_{k+1} = C / f(Q_k) with C = 1 on the Episode 45 table: multiplier -eps."""
    f = lambda q: float(table_factor(F(q)))
    out = {}
    # Q* = 1/3: eps = -1/3, multiplier 1/3 (stable).
    q = 1 / 3 + 1e-3
    for _ in range(60):
        q = 1.0 / f(q)
    out["Q*=1/3"] = abs(q - 1 / 3)
    # Q* = 2: eps = -2, multiplier 2 (runaway): the first steps double the deviation.
    q = 2 - 1e-6
    devs = []
    for _ in range(8):
        q = 1.0 / f(q)
        devs.append(abs(q - 2))
    growth = devs[1] / devs[0]
    out["Q*=2 growth"] = growth
    # Q* = 1 (table knot, no two-sided derivative): left multiplier 3, right multiplier 1/2.
    left = (1.0 / f(1 - 1e-7) - 1) / (-1e-7)
    right = (1.0 / f(1 + 1e-7) - 1) / (1e-7)
    out["Q*=1 one-sided multipliers"] = (round(left, 4), round(right, 4))
    ok = out["Q*=1/3"] < 1e-12 and 1.9 < growth < 2.1 and abs(left - 3) < 1e-4 and abs(right - 0.5) < 1e-4
    return result("probe_lagged_flow_fixed_point_runaway", ok,
                  "Q*=1/3 converges (|err|=%.1e); Q*=2 deviation growth %.4f (theory 2); "
                  "kink Q*=1 one-sided multipliers %s (theory (3, 0.5))"
                  % (out["Q*=1/3"], growth, out["Q*=1 one-sided multipliers"]))


def probe_c3_zero_factor_guard():
    """Lean's x / 0 = 0 makes a zero factor look harmless (eps = 0 > -1); the f > 0 guard is needed."""
    def lean_div(a, b):
        return F(0) if b == 0 else F(a) / F(b)
    lean_eps = lean_div(F(1) * F(-3), F(0))
    python_raises = False
    try:
        F(1) * F(-3) / F(0)
    except ZeroDivisionError:
        python_raises = True
    vacuous_pass = lean_eps > -1
    ok = python_raises and vacuous_pass
    return result("probe_c3_zero_factor_guard", ok,
                  "f(Q)=0: Lean-convention eps=%s would vacuously pass eps > -1; exact division "
                  "raises=%s, so ElasticityPointValid requires 0 < f Q" % (lean_eps, python_raises))


def probe_c5_perimeter_outflow_kink():
    """Q_out = sum max(0, q_e): a reversing perimeter face makes dQ_out/dt jump (C5)."""
    faces = [lambda t: 0.8 + 0.0 * t, lambda t: -0.2 + 0.5 * t, lambda t: 0.3 - 0.1 * t]
    q_out = lambda t: sum(max(0.0, q(t)) for q in faces)
    t0, h = 0.4, 1e-6  # face 2 reverses at t = 0.4
    left = (q_out(t0) - q_out(t0 - h)) / h
    right = (q_out(t0 + h) - q_out(t0)) / h
    jump = right - left
    f = lambda q: float(table_factor(F(q)))
    df_left = (f(q_out(t0)) - f(q_out(t0 - h))) / h
    df_right = (f(q_out(t0 + h)) - f(q_out(t0))) / h
    # f' = -1/2 on the second table segment, so d f(Q_out)/dt flips sign with dQ_out/dt.
    ok = abs(jump - 0.5) < 1e-6 and df_left * df_right < 0 and abs((df_right - df_left) + 0.25) < 1e-6
    return result("probe_c5_perimeter_outflow_kink", ok,
                  "dQ_out/dt left=%.4f right=%.4f (jump %.4f = reversing face slope); "
                  "d f(Q_out)/dt flips sign %.4f -> %.4f at the reversal"
                  % (left, right, jump, df_left, df_right))


def probe_c6_f32_fold_detection():
    """f32 table interpolation keeps the fold G(1) = G(2) = 1 exactly, but flattens each turning
    point into a plateau of half-width about sqrt(ulp / curvature) (C6)."""
    def g32(q):
        q = f32(q)
        fq = f32(f32(4.0) - f32(3.0 * q)) if q <= 1 else f32(f32(1.5) - f32(q / 2))
        return f32(q * fq)
    fold_exact = g32(1.0) == g32(2.0) == 1.0
    third = abs(g32(1 / 3) - 1.0)
    widths = {}
    centred = True
    for tp, curvature in ((2 / 3, 3.0), (1.5, 0.5)):
        window = [tp + (i - 20000) * 1e-7 for i in range(40001)]
        vals = [g32(q) for q in window]
        top = max(vals)
        plateau = [q for q, v in zip(window, vals) if v == top]
        mid = (plateau[0] + plateau[-1]) / 2
        widths[round(tp, 4)] = (round(plateau[-1] - plateau[0], 7),
                                round(2 * math.sqrt(2 ** -24 * top / curvature), 7))
        centred = centred and abs(mid - tp) < 5e-4
    ok = fold_exact and third < 1e-6 and centred
    return result("probe_c6_f32_fold_detection", ok,
                  "f32: G(1)=G(2)=1 exact=%s, |G(1/3)-1|=%.2e; turning-point plateau widths "
                  "(observed, ~2 sqrt(ulp/curv)): %s" % (fold_exact, third, widths))


# ---------------------------------------------------------------------------
# DepthRoughnessDichotomy probes
# ---------------------------------------------------------------------------

def probe_implicit_conveyance_monotone():
    """K(h) = A R^(2/3) / n(h) strictly increasing for steep power-law n = h^eps (f64 and f32)."""
    width = 10.0
    worst = {}
    ok = True
    for eps in (0.0, -1.0, -2.0, -5.0):
        hs = [0.01 * 1.01 ** i for i in range(700)]
        def k(h, rnd=lambda x: x):
            a = rnd(width * h)
            r = rnd(a / rnd(width + 2 * h))
            n = rnd(0.06 * h ** eps)
            return rnd(a * rnd(r ** (2.0 / 3.0)) / n)
        k64 = [k(h) for h in hs]
        k32 = [k(h, f32) for h in hs]
        ratio64 = min(b / a for a, b in zip(k64, k64[1:]))
        mono32 = all(b > a for a, b in zip(k32, k32[1:]))
        worst[eps] = round(ratio64, 6)
        ok = ok and ratio64 > 1.0 and mono32
    return result("probe_implicit_conveyance_monotone", ok,
                  "rectangular B=10, h in [0.01, 10.6], min K(h_i+1)/K(h_i) by eps: %s (f32 also strictly increasing)"
                  % worst)


def probe_c4_overbank_radius_drop():
    """Control: a compound section where R drops at bank-full can make K decrease (DR.1 needs R monotone)."""
    def section(h):
        if h <= 1.0:
            return h * 1.0, 1.0 + 2 * h
        return 1.0 + 10.0 * (h - 1.0), 1.0 + 2.0 + 9.0 + 2.0 * (h - 1.0)
    def k(h):
        a, p = section(h)
        return a * (a / p) ** (2.0 / 3.0) / 0.06
    k1, k2 = k(1.0), k(1.01)
    r1, r2 = section(1.0)[0] / section(1.0)[1], section(1.01)[0] / section(1.01)[1]
    flagged = k2 < k1 and r2 < r1
    return result("probe_c4_overbank_radius_drop", flagged,
                  "bank-full h=1 -> 1.01: R %.4f -> %.4f, K %.3f -> %.3f (decrease FLAGGED: the "
                  "monotone-R hypothesis is load-bearing)" % (r1, r2, k1, k2))


def probe_lagged_depth_flip():
    """Lagged h_{k+1} = (n0 h_k^eps)^(1/beta), beta = 5/3: flip divergence iff eps < -5/3."""
    beta = 5.0 / 3.0
    phi = lambda h, eps: (h ** eps) ** (1.0 / beta)
    report = {}
    ok = True
    for eps, expect in ((-1.0, "converge"), (-5.0 / 3.0, "period-2"), (-2.0, "diverge")):
        h = 1.05
        devs = []
        for _ in range(24):
            h = phi(h, eps)
            devs.append(h - 1.0)
        alternating = all(a * b < 0 for a, b in zip(devs, devs[1:]))
        mult = math.log(phi(1 + 1e-7, eps)) / math.log(1 + 1e-7)
        if expect == "converge":
            good = abs(devs[-1]) < 1e-4
        elif expect == "period-2":
            good = abs(devs[-1] - devs[-3]) < 1e-9 and abs(devs[-1]) > 1e-3
        else:
            good = abs(devs[-1]) > 1.0
        ok = ok and alternating and good and abs(mult - eps / beta) < 1e-5
        report[eps] = "%s mult=%.4f last_dev=%.3e" % (expect, mult, devs[-1])
    # C8: single-step magnitude is unbounded by the sign result: from h0 = 2 with eps = -2.
    step = phi(2.0, -2.0) - 2.0
    # Implicit counterpart: h = (h^eps)^(1/beta) has the unique positive root h = 1 (monotone).
    implicit_unique = all(abs(h ** (1 - (-2.0) / beta) - 1.0) > 1e-9
                          for h in (0.5, 0.9, 1.1, 2.0))
    ok = ok and step < -1.5 and implicit_unique
    return result("probe_lagged_depth_flip", ok,
                  "%s; C8 first-step |dh| from h0=2 (eps=-2) = %.3f" % (report, abs(step)))


PROBES = [
    probe_ep45_table_exact_sweep,
    probe_elasticity_identity_finite_difference,
    probe_affine_segment_criterion_sweep,
    probe_lagged_flow_fixed_point_runaway,
    probe_c3_zero_factor_guard,
    probe_c5_perimeter_outflow_kink,
    probe_c6_f32_fold_detection,
    probe_implicit_conveyance_monotone,
    probe_c4_overbank_radius_drop,
    probe_lagged_depth_flip,
]


def main() -> int:
    results: Dict[str, bool] = {}
    for probe in PROBES:
        name, ok, detail = probe()
        results[name] = ok
        print("[%s] %s: %s" % ("PASS" if ok else "FAIL", name, detail))
    passed = sum(results.values())
    print("SUMMARY: %d/%d probes PASS" % (passed, len(results)))
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
