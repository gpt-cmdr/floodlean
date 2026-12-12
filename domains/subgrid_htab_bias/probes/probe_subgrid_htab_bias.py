#!/usr/bin/env python3
"""Standalone Python model-level (exact-rational / numerical) control checks paired with
`domains/subgrid_htab_bias` (FloodLean v2.2).

The formulas here are implemented independently of the Lean sources. They are **model-level (L1)**
checks: no compiled HEC-RAS engine is run, so compiled-engine `L2` differential verification
remains pending. Probes marked "not modelled" demonstrate a gap between the Lean model and an
engine-style table lookup; they are not evidence about any engine.

Run with zero bytecode pollution (standard library only):
    python -I -B domains/subgrid_htab_bias/probes/probe_subgrid_htab_bias.py

Author: William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation
        (ORCID: 0009-0009-3288-8204)
License: MIT
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction as F
from typing import Callable, List, Sequence, Tuple

SEED = 20261212
Table = List[Tuple[F, F]]


def require(cond: bool, message: str) -> None:
    """Fail loudly (unlike `assert`, this is not stripped by `python -O`)."""
    if not cond:
        raise RuntimeError(message)


# ---------------------------------------------------------------------------
# Model formulas
# ---------------------------------------------------------------------------

def pos(x):
    return x if x > 0 else 0 * x


def storage(beds: Sequence[F], weight: F, z: F) -> F:
    """V(z) = sum_p weight * max(0, z - b_p): equal-area raster pixels."""
    return sum((weight * pos(z - b) for b in beds), F(0))


def tab_v(table: Table, sa, x):
    """Mirror of the Spec `tabV`: 0 at/below the first knot, chords between knots (segment =
    first knot with x <= z_{k+1}), slope `sa` above the last knot."""
    if not table or x <= table[0][0]:
        return 0 * sa
    for (a, va), (b, vb) in zip(table, table[1:]):
        if x <= b:
            return va + (vb - va) / (b - a) * (x - a)
    za, va = table[-1]
    return va + sa * (x - za)


def slopes(table: Table) -> List[F]:
    return [(vb - va) / (b - a) for (a, va), (b, vb) in zip(table, table[1:])]


def random_cell(rng: random.Random) -> Tuple[List[F], F, Table]:
    """A random pixel cell and its full exact table (knots at every distinct bed level)."""
    n = rng.randint(2, 12)
    beds = sorted(F(rng.randint(0, 400), 40) for _ in range(n))
    weight = F(rng.randint(1, 9), rng.randint(1, 4))
    levels = sorted(set(beds) | {beds[-1] + F(rng.randint(1, 40), 10)})
    return beds, weight, [(z, storage(beds, weight, z)) for z in levels]


def probes_points(table: Table) -> List[F]:
    zs = [z for z, _ in table]
    mids = [(a + b) / 2 for a, b in zip(zs, zs[1:])]
    return zs + mids


def K(a: float, p: float) -> float:
    return 0.0 if a == 0 else a ** (5.0 / 3.0) / p ** (2.0 / 3.0)


def Kn(a: float, p: float, n: float) -> float:
    return K(a, p) / n


# ---------------------------------------------------------------------------
# Storage / table probes (T1, T2, T3, T5)
# ---------------------------------------------------------------------------

def probe_storage_convexity() -> str:
    """T1: convexity, monotonicity, A_surf-Lipschitz, zero below bed."""
    rng = random.Random(SEED)
    for _ in range(2000):
        beds, w, _t = random_cell(rng)
        area = w * len(beds)
        z1, z2 = sorted(F(rng.randint(-100, 600), 40) for _ in range(2))
        t = F(rng.randint(0, 10), 10)
        mid = t * z1 + (1 - t) * z2
        require(storage(beds, w, mid) <= t * storage(beds, w, z1) + (1 - t) * storage(beds, w, z2),
                "convexity violated")
        d = storage(beds, w, z2) - storage(beds, w, z1)
        require(0 <= d <= area * (z2 - z1), "monotone/Lipschitz violated")
        require(storage(beds, w, beds[0]) == 0, "V must vanish at the lowest bed")
    return "2000 cells: convex, 0 <= dV <= A_surf dz, V(z_min) = 0"


def probe_storage_pixel_additivity() -> str:
    """T2: parent storage equals the sum of child storages at equal z (exact rationals)."""
    rng = random.Random(SEED + 1)
    for _ in range(1000):
        beds, w, _t = random_cell(rng)
        labels = [rng.randrange(4) for _ in beds]
        z = F(rng.randint(-40, 600), 40)
        parts = [[b for b, lab in zip(beds, labels) if lab == k] for k in range(4)]
        require(sum((storage(p, w, z) for p in parts), F(0)) == storage(beds, w, z),
                "additivity violated")
    return "1000 random 4-way partitions: exact equality"


def probe_chord_dominance_sweep() -> str:
    """T3: every knot subset (with first value 0) lies on or above V on [first, last]."""
    rng = random.Random(SEED + 2)
    checked = 0
    for _ in range(3000):
        beds, w, full = random_cell(rng)
        keep = [full[0]] + [k for k in full[1:] if rng.random() < 0.4]
        sa = F(rng.randint(0, 20), 3)
        for x in probes_points(full):
            if keep[0][0] <= x <= keep[-1][0]:
                require(tab_v(keep, sa, x) >= storage(beds, w, x), "chord below V")
                checked += 1
    return f"{checked} evaluations on random knot subsets: V_hat >= V"


def probe_single_knot_branch() -> str:
    """Ledger: a single-knot table returns sa*(x - z0) above the knot; no slope pairs exist."""
    t = [(F(1), F(0))]
    require(tab_v(t, F(3), F(1)) == 0 and tab_v(t, F(3), F(5, 2)) == F(9, 2), "single knot")
    return "single-knot table: 0 at/below z0, slope sa above"


def probe_above_table_slope() -> str:
    """Ledger: above-table slope sa is a free override; with last knot below the highest bed it
    over-predicts storage."""
    beds, w = [F(0), F(2)], F(1, 2)
    t = [(F(0), F(0)), (F(1), storage(beds, w, F(1)))]
    sa = w * len(beds)
    x = F(3)
    require(tab_v(t, sa, x) > storage(beds, w, x), "expected over-prediction above table")
    return f"above-table V_hat - V = {tab_v(t, sa, x) - storage(beds, w, x)} (not covered by T3/T4)"


def probe_knot_continuity() -> str:
    """Ledger: the segment choice at a knot does not change the value (continuity)."""
    rng = random.Random(SEED + 3)
    eps = F(1, 10**9)
    for _ in range(500):
        _b, w, full = random_cell(rng)
        sa = w * 3
        for (z, v), (z_next, v_next) in zip(full[1:-1], full[2:]):
            require(tab_v(full, sa, z) == v, "value at knot")
            right = tab_v(full, sa, z + eps)
            require(right - v == (v_next - v) / (z_next - z) * eps, "jump at knot")
    return "500 tables: knot values exact from both sides"


def probe_total_function_guard() -> str:
    """Ledger: Lean's x/0 = 0 would give slope 0 for a duplicate knot; strict increase is
    required by every theorem."""
    a = b = F(1)
    lean_slope = F(0) if b - a == 0 else (F(2) - F(1)) / (b - a)
    require(lean_slope == 0, "total-function convention")
    return "duplicate knot would read slope 0 under x/0 = 0; theorems require strictly increasing z"


def probe_first_knot_discontinuity() -> str:
    """Negative control: without V(z_first) = 0 the lookup jumps and dominance fails (V = 1)."""
    t = [(F(0), F(1)), (F(1), F(1))]
    require(tab_v(t, F(0), F(0)) == 0 < 1, "expected the refutation")
    return "V = 1, x = 0: V_hat = 0 < V = 1 (first-revision T3 is false)"


def probe_nan_guard_not_modelled() -> str:
    """Ledger (not modelled): a NaN elevation makes every comparison False; an engine-style guard
    must intercept it, while the real-number model has no NaN."""
    nan = float("nan")
    require(not (nan <= 0.0) and not (nan <= 1.0) and math.isnan(tab_v([(0.0, 0.0), (1.0, 1.0)], 2.0, nan)),
            "NaN behaviour changed")
    return "unguarded float lookup of NaN yields NaN; the engine guard is outside the Lean model"


def probe_dry_branch_guard() -> str:
    """Ledger (partly modelled): at/below z0 the model volume is 0; a non-zero slope that a
    lookup may report there is not modelled."""
    t = [(F(0), F(0)), (F(1), F(1, 4))]
    for x in (F(-3), F(0)):
        require(tab_v(t, F(1), x) == 0, "dry volume")
    return f"dry volume 0; first chord slope {slopes(t)[0]} is not represented"


def probe_chord_quarter_bound() -> str:
    """T5: 0 <= chord - V <= (b-a)(m_hi - m_lo)/4 for convex piecewise-linear V."""
    rng = random.Random(SEED + 4)
    worst = F(0)
    for _ in range(3000):
        beds, w, _t = random_cell(rng)
        a = F(rng.randint(0, 200), 40)
        b = a + F(rng.randint(1, 200), 40)
        va, vb = storage(beds, w, a), storage(beds, w, b)
        cuts = [a] + [z for z in beds if a < z < b] + [b]
        secs = [(storage(beds, w, q) - storage(beds, w, p)) / (q - p) for p, q in zip(cuts, cuts[1:]) if q > p]
        lo, hi = min(secs), max(secs)
        bound = (b - a) * (hi - lo) / 4
        for x in cuts + [(p + q) / 2 for p, q in zip(cuts, cuts[1:])]:
            err = va + (vb - va) / (b - a) * (x - a) - storage(beds, w, x)
            require(0 <= err <= bound, "quarter bound violated")
            if bound > 0:
                worst = max(worst, err / bound)
    tight = F(0) + (F(1, 2) - F(0)) * F(1, 2) - pos(F(1, 2) - F(1, 2))  # chord(1/2) - V(1/2), V = (x - 1/2)^+
    require(tight == F(1, 4), "tightness instance")
    return f"3000 segments, max err/bound = {float(worst):.3f}; (x-1/2)^+ attains 1/4"


def probe_v1_negative_controls() -> str:
    """The four first-revision statements (T3, T4, T5, T6) are false on exact instances."""
    # T3
    require(tab_v([(F(0), F(1)), (F(1), F(1))], F(0), F(0)) < 1, "T3 control")

    # T4: V = max(100 - 20000x, 20000(x - 1/200)); V(z_first) = 100 != 0
    def v(x: F) -> F:
        return max(100 - 20000 * x, 20000 * (x - F(1, 200)))

    t4 = [(F(0), F(100)), (F(1, 100), F(100))]
    sa, tau = F(1), F(1, 100)
    for k in range(-2000, 6001):
        x = F(k, 100000)
        require(tab_v(t4, sa, x - tau) <= v(x), "RuleE should hold")
    bias = tab_v(t4, sa, F(1, 200)) - v(F(1, 200))
    require(bias == 100 and bias > tau * sa, "T4 control")
    # T5
    err = F(0) + (F(-1) - F(0)) * F(1, 2) - (-F(1, 2) ** 2)
    require(err == -F(1, 4), "T5 control")
    # T6
    t = [(F(0), F(10)), (F(1), F(11))]
    tp = [(F(1, 100), F(10)), (F(101, 100), F(11))]
    diff = abs(tab_v(tp, F(1), F(1, 100)) - tab_v(t, F(1), F(1, 100)))
    require(diff == F(1001, 100) and diff > 1000 * F(1, 100), "T6 control")
    return f"T3 (V=1), T4 (bias {bias} = {bias / (tau * sa)}x tau*sa), T5 (-1/4), T6 ({diff})"


# ---------------------------------------------------------------------------
# Filter / quantisation probes (T4, T6)
# ---------------------------------------------------------------------------

def rule_e_holds(beds, w, table: Table, sa: F, tau: F) -> bool:
    """RuleE for all real x: both sides are piecewise linear, so checking every breakpoint (and
    one point beyond, where the slopes are sa >= A_surf) is exhaustive."""
    pts = [z + tau for z, _ in table] + list(beds)
    pts += [min(pts) - 1, max(pts) + 1, max(pts) + 100]
    return all(tab_v(table, sa, x - tau) <= storage(beds, w, x) for x in pts)


def probe_filter_bound_decimation() -> str:
    """T4: whenever every hypothesis holds, 0 <= V_hat - V <= tau * sa on [first, last]."""
    rng = random.Random(SEED + 5)
    used, worst = 0, F(0)
    while used < 1500:
        beds, w, full = random_cell(rng)
        keep = [full[0]] + [k for k in full[1:-1] if rng.random() < 0.5] + [full[-1]]
        sa = w * len(beds)
        tau = F(rng.randint(1, 80), 40)
        if not (all(s <= sa for s in slopes(keep)) and rule_e_holds(beds, w, keep, sa, tau)):
            continue
        used += 1
        for x in probes_points(full):
            bias = tab_v(keep, sa, x) - storage(beds, w, x)
            require(0 <= bias <= tau * sa, "filter bound violated")
            worst = max(worst, bias / (tau * sa))
    require(worst > F(1, 2), "probe lacks power: bound never approached")
    return f"{used} instances satisfying all hypotheses, max bias/(tau*sa) = {float(worst):.3f}"


def probe_f32_perturbation() -> str:
    """T6: |V_hat' - V_hat| <= delta_V + M delta_z on the common range (includes cases with
    2 delta_z >= minimum spacing)."""
    rng = random.Random(SEED + 6)
    used = wide = 0
    while used < 3000:
        n = rng.randint(1, 7)
        t: Table = [(F(rng.randint(-20, 20), 10), F(0))]
        for _ in range(n - 1):
            z, v = t[-1]
            t.append((z + F(rng.randint(1, 30), 20), v + F(rng.randint(-30, 30), 10)))
        dz, dv = F(rng.randint(0, 30), 100), F(rng.randint(0, 30), 100)
        tp = [(t[0][0] + dz * F(rng.randint(-10, 10), 10), F(0))]
        for z, v in t[1:]:
            tp.append((z + dz * F(rng.randint(-10, 10), 10), v + dv * F(rng.randint(-10, 10), 10)))
        if any(b <= a for (a, _), (b, _) in zip(tp, tp[1:])):
            continue
        m = max((abs(s) for s in slopes(t)), default=F(0))
        lo, hi = max(t[0][0], tp[0][0]), min(t[-1][0], tp[-1][0])
        if lo > hi:
            continue
        used += 1
        if n > 1 and 2 * dz >= min(b - a for (a, _), (b, _) in zip(t, t[1:])):
            wide += 1
        pts = [lo, hi] + [z for z, _ in t + tp if lo <= z <= hi]
        pts += [lo + (hi - lo) * F(rng.randint(0, 1000), 1000) for _ in range(5)]
        for x in pts:
            require(abs(tab_v(tp, F(7), x) - tab_v(t, F(7), x)) <= dv + m * dz, "T6 violated")
    qt = [(F(0), F(0)), (F(3), F(2)), (F(6), F(4))]
    qtp = [(F(1, 100), F(0)), (F(301, 100), F(199, 100)), (F(601, 100), F(399, 100))]
    x = F(301, 100)
    require(abs(tab_v(qtp, F(1), x) - tab_v(qt, F(1), x)) == F(1, 100) + F(2, 3) * F(1, 100),
            "tightness instance")
    return f"{used} instances ({wide} with 2 dz >= min spacing); bound attained on qT/qT'"


def probe_f32_knot_collapse() -> str:
    """Ledger: rounding can collapse knots; strict monotonicity of the perturbed list is a
    hypothesis, not a consequence."""
    t = [1024.0, 1024.0 + 2.0 ** -13]
    collapsed = [round(z * 4096) / 4096 for z in t]
    require(collapsed[0] == collapsed[1], "expected collapse at this quantisation")
    return "two distinct knots collapse under 2^-12 rounding; excluded by hypothesis"


# ---------------------------------------------------------------------------
# grad-z and budget probes (T7, T8)
# ---------------------------------------------------------------------------

def gradz_term(beds, wses, weight, zbar) -> F:
    coarse = storage(beds, weight, zbar)
    exact = sum((weight * pos(z - b) for z, b in zip(wses, beds)), F(0))
    return coarse - exact


def probe_gradz_lipschitz_bound() -> str:
    """T7: |V(zbar) - sum (z - b)^+| <= sum |z - zbar|."""
    rng = random.Random(SEED + 7)
    signs = set()
    for _ in range(3000):
        beds, w, _t = random_cell(rng)
        wses = [F(rng.randint(0, 400), 40) for _ in beds]
        zbar = sum(wses, F(0)) / len(wses)
        term = gradz_term(beds, wses, w, zbar)
        require(abs(term) <= sum((w * abs(z - zbar) for z in wses), F(0)), "T7 violated")
        signs.add((term > 0) - (term < 0))
    require({1, -1} <= signs, "both signs expected")
    return "3000 instances within bound; both signs observed"


def probe_gradz_sign_witness() -> str:
    """T7w / T8-sign: beds (0,3) give +1/2, beds (3,0) give -1/2; with the exact table the total
    error has no sign either."""
    wses, w, zbar = [F(1, 2), F(5, 2)], F(1, 2), F(3, 2)
    plus = gradz_term([F(0), F(3)], wses, w, zbar)
    minus = gradz_term([F(3), F(0)], wses, w, zbar)
    require(plus == F(1, 2) and minus == F(-1, 2), "sign witness")
    table = [(F(0), F(0)), (F(3), F(3, 2))]
    for beds, expected in (([F(0), F(3)], F(1, 2)), ([F(3), F(0)], F(-1, 2))):
        require(rule_e_holds(beds, w, table, F(1), F(0)), "RuleE with tau = 0")
        err = tab_v(table, F(1), zbar) - sum((w * pos(z - b) for z, b in zip(wses, beds)), F(0))
        require(err == expected, "total error sign")
    return "grad-z term and total error: +1/2 and -1/2"


def probe_budget_telescoping() -> str:
    """T8: E = I + F + Q + G exactly, and the interval bound."""
    rng = random.Random(SEED + 8)
    for _ in range(3000):
        exact, base, filt, f32, sloped = (F(rng.randint(-500, 500), 97) for _ in range(5))
        i, f, q, g, e = base - exact, filt - base, f32 - filt, exact - sloped, f32 - sloped
        require(e == i + f + q + g, "telescoping")
        ib, tau_sa, qb, gb = max(i, 0), max(f, 0), abs(q), abs(g)
        if i >= 0 and f >= 0:
            require(-qb - gb <= e <= ib + tau_sa + qb + gb, "interval")
    return "3000 stage tuples: exact identity; interval holds when I, F >= 0"


# ---------------------------------------------------------------------------
# Conveyance probes (T9)
# ---------------------------------------------------------------------------

def _random_faces(rng: random.Random, dry_fraction: float = 0.0):
    faces = []
    for _ in range(rng.randint(2, 8)):
        if rng.random() < dry_fraction:
            faces.append((0.0, 0.0, 10 ** rng.uniform(-2, -0.5)))
        else:
            faces.append((10 ** rng.uniform(-2, 2), 10 ** rng.uniform(-1, 2), 10 ** rng.uniform(-2, -0.5)))
    return faces


def probe_conveyance_subadditivity() -> str:
    """T9 / T9-F / T9-HE: coarse conveyance <= sum of sub-face conveyances (uniform n and
    Horton-Einstein), including dry sub-faces."""
    rng = random.Random(SEED + 9)
    min_u = min_he = math.inf
    for _ in range(20000):
        faces = _random_faces(rng, dry_fraction=0.3)
        a_t = sum(a for a, _, _ in faces)
        p_t = sum(p for _, p, _ in faces)
        if p_t == 0:
            require(K(a_t, p_t) == 0.0, "all dry")
            continue
        wet = [(a, p, n) for a, p, n in faces if p > 0]
        ru = sum(K(a, p) for a, p, _ in faces) / K(a_t, p_t)
        n_he = (sum(p * n ** 1.5 for _, p, n in wet) / p_t) ** (2.0 / 3.0)
        rh = sum(Kn(a, p, n) for a, p, n in wet) / Kn(a_t, p_t, n_he)
        min_u, min_he = min(min_u, ru), min(min_he, rh)
    require(min_u >= 1 - 1e-12 and min_he >= 1 - 1e-12, "sub-additivity violated")
    require(abs(K(3, 3) - (K(1, 1) + K(2, 2))) < 1e-12, "equality at equal radius")
    require(K(9, 3) < K(1, 1) + K(8, 2), "strict witness")
    return f"20000 N-way splits: min ratio uniform {min_u:.12f}, HE {min_he:.12f}"


def probe_conveyance_dichotomy() -> str:
    """T9-lin: linear P-weighted n breaks sub-additivity (exact witness and Monte Carlo)."""
    faces = [(10.0, 1.0, 0.10), (1.0, 10.0, 0.01)]
    n_lin = F(1 * 1, 10) + F(10, 100)
    n_lin = n_lin / 11
    require(n_lin == F(1, 55), "n_P = 1/55")
    k_coarse = Kn(11.0, 11.0, float(n_lin))
    total = sum(Kn(*face) for face in faces)
    require(abs(k_coarse - 605.0) < 1e-9 and total < 605.0, "linear witness")
    rng = random.Random(SEED + 10)
    bad = 0
    for _ in range(20000):
        fs = _random_faces(rng)[:2]
        a_t, p_t = sum(x[0] for x in fs), sum(x[1] for x in fs)
        n_p = sum(p * n for _, p, n in fs) / p_t
        if sum(Kn(*x) for x in fs) / Kn(a_t, p_t, n_p) < 1 - 1e-12:
            bad += 1
    require(bad > 0, "expected random violations")
    return f"K_coarse = 605 > {total:.2f} (ratio {total / k_coarse:.4f}); {bad}/20000 random violations"


def probe_interior_perimeter() -> str:
    """T9-int: a shared interior interface (coarse P < P1 + P2) breaks sub-additivity."""
    require(K(1, 1) + K(1, 1) < K(2, 1), "interior perimeter witness")
    return f"2 < K(2,1) = {K(2, 1):.4f}"


def probe_dry_subface_convention() -> str:
    """Ledger: K(0,0) = 0 by convention; a dry sub-face with A > 0 and P = 0 is excluded."""
    require(K(0.0, 0.0) == 0.0, "dry convention")
    require(K(1, 1) + K(0, 0) == K(1, 1), "dry sub-face neutral")
    # Under Lean's x/0 = 0 a wet area with zero perimeter would contribute 0 conveyance:
    a1, p1, a2, p2 = 1.0, 1.0, 5.0, 0.0
    lean_sum = K(a1, p1) + 0.0
    require(K(a1 + a2, p1 + p2) > lean_sum, "hypothesis P=0 -> A=0 is load-bearing")
    return "P = 0 -> A = 0 is load-bearing (x/0 = 0 would otherwise break the inequality)"


def probe_engine_radius_gap() -> str:
    """Ledger (not modelled): interpolating A, P and R independently in stage does not give the
    exact-section conveyance A^(5/3)/P^(2/3)."""
    (a0, p0), (a1, p1) = (1.0, 2.0), (6.0, 3.0)
    a, p = (a0 + a1) / 2, (p0 + p1) / 2
    r = (a0 / p0 + a1 / p1) / 2
    engine, exact = a * r ** (2.0 / 3.0), K(a, p)
    require(abs(engine / exact - 1) > 0.01, "expected a gap")
    return f"interpolated-R conveyance / exact-section = {engine / exact:.4f} (T9 does not transfer)"


def probe_face_above_table_model() -> str:
    """Ledger (not modelled): above the last face knot, constant perimeter with radius scaled by
    area differs from a section whose perimeter keeps growing."""
    length, a_top, p_top, depth = 10.0, 20.0, 12.0, 3.0
    a = a_top + depth * length
    r_scaled = (a_top / p_top) * a / a_top
    held = a * r_scaled ** (2.0 / 3.0)
    walls = K(a, p_top + 2 * depth)
    require(abs(held / walls - 1) > 0.01, "expected a gap")
    return f"held-perimeter / vertical-wall conveyance = {held / walls:.4f}"


def probe_face_filter_model() -> str:
    """Ledger (not modelled): dropping face-table knots changes the interpolated conveyance."""
    stages = [(z, 2 * z * z, 2 + 4.5 * z) for z in (0.5, 1.0, 1.5)]
    (_, a0, p0), (_, a_mid, p_mid), (_, a1, p1) = stages
    filtered = K((a0 + a1) / 2, (p0 + p1) / 2)
    require(abs(filtered / K(a_mid, p_mid) - 1) > 0.01, "expected a change")
    return f"filtered / unfiltered mid-stage conveyance = {filtered / K(a_mid, p_mid):.4f}"


PROBES: List[Callable[[], str]] = [
    probe_storage_convexity,
    probe_storage_pixel_additivity,
    probe_chord_dominance_sweep,
    probe_single_knot_branch,
    probe_above_table_slope,
    probe_knot_continuity,
    probe_total_function_guard,
    probe_first_knot_discontinuity,
    probe_nan_guard_not_modelled,
    probe_dry_branch_guard,
    probe_chord_quarter_bound,
    probe_v1_negative_controls,
    probe_filter_bound_decimation,
    probe_f32_perturbation,
    probe_f32_knot_collapse,
    probe_gradz_lipschitz_bound,
    probe_gradz_sign_witness,
    probe_budget_telescoping,
    probe_conveyance_subadditivity,
    probe_conveyance_dichotomy,
    probe_interior_perimeter,
    probe_dry_subface_convention,
    probe_engine_radius_gap,
    probe_face_above_table_model,
    probe_face_filter_model,
]


def main() -> int:
    failures = 0
    for probe in PROBES:
        try:
            print(f"PASS {probe.__name__}: {probe()}")
        except Exception as exc:  # noqa: BLE001 - report every probe, then fail
            failures += 1
            print(f"FAIL {probe.__name__}: {exc}")
    print(f"{len(PROBES) - failures}/{len(PROBES)} model-level probes passed; engine L2 pending")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
