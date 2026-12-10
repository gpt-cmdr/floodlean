#!/usr/bin/env python3
"""Stage 1 falsifier for the A1F-011 Stoker statements.

Standard library only:  python -I domains/benchmark1d2d/falsify/stoker_fraction.py [--trials N]

Exact part: choosing k = sqrt(g (h + hr) / (2 h hr)) as the free rational (so
g = 2 h hr k^2 / (h + hr)) makes the shock velocity u = (h - hr) k and the shock speed
S = h u / (h - hr) rational, and the Rankine-Hugoniot mass and momentum conditions and
both Lax inequalities are checked exactly. A wrong momentum flux (no pressure jump) must
be rejected. Monotonicity of the star residual, its signs at hr and hl, the continuity of
the rarefaction with the star state, and the A1F-011 bracket are checked with 60-digit
decimals.
"""
from __future__ import annotations

import argparse
import random
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 60


def rh_exact(h: F, hr: F, k: F) -> list[str]:
    bad = []
    g = 2 * h * hr * k * k / (h + hr)
    u = (h - hr) * k
    S = h * u / (h - hr)
    if S * (h - hr) != h * u - hr * 0:
        bad.append("mass RH")
    if S * (h * u - 0) != (h * u * u + g * h * h / 2) - (hr * 0 + g * hr * hr / 2):
        bad.append("momentum RH")
    if S * (h * u) == h * u * u:             # false statement: momentum flux without pressure
        bad.append("FALSE no-pressure RH accepted")
    if not S * S > g * hr:
        bad.append("Lax: S > sqrt(g hr)")
    if not (S - u) ** 2 < g * h:              # S < u + c* with S > u
        bad.append("Lax: S < u* + c*")
    if not S > u:
        bad.append("S > u*")
    return bad


def sq(x):
    return D(x).sqrt()


def shock_vel(g, hr, h):
    return (h - hr) * sq(g * (h + hr) / (2 * h * hr))


def residual(g, hl, hr, h):
    return 2 * (sq(g * hl) - sq(g * h)) - shock_vel(g, hr, h)


def bisect_root(g, hl, hr):
    lo, hi = hr, hl
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if residual(g, hl, hr, m) > 0 else (lo, m)
    return (lo + hi) / 2


def rpos(rng, lo=1, hi=10 ** 4):
    return F(rng.randint(lo, hi), rng.randint(lo, hi))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    fails = 0
    for _ in range(a.trials):
        hr = rpos(rng)
        h = hr * (1 + rpos(rng))
        k = rpos(rng)
        for b in rh_exact(h, hr, k):
            fails += 1
            print("COUNTEREXAMPLE", b, h, hr, k)
    for _ in range(a.trials // 10):
        hr = D(rng.randint(1, 10 ** 6)) / 10 ** 6
        hl = hr * (1 + D(rng.randint(1, 10 ** 6)) / 10 ** 4)
        g = D(rng.randint(1, 10 ** 6)) / 10 ** 4
        if not residual(g, hl, hr, hr) > 0 or not residual(g, hl, hr, hl) < 0:
            fails += 1; print("end signs", g, hl, hr)
        pts = sorted(hr + (hl - hr) * D(rng.randint(0, 10 ** 6)) / 10 ** 6 for _ in range(20))
        vals = [residual(g, hl, hr, p) for p in pts]
        if any(v2 > v1 for (p1, v1), (p2, v2) in zip(zip(pts, vals), zip(pts[1:], vals[1:])) if p2 > p1):
            fails += 1; print("residual not decreasing", g, hl, hr)
        hs = bisect_root(g, hl, hr)
        cl, cs = sq(g * hl), sq(g * hs)
        us = 2 * (cl - cs)
        xi = us - cs                               # rarefaction tail speed
        h_fan = (2 * cl - xi) ** 2 / (9 * g)
        u_fan = 2 * (xi + cl) / 3
        if abs(h_fan - hs) > D(10) ** -40 or abs(u_fan - us) > D(10) ** -40:
            fails += 1; print("fan does not meet the star state", g, hl, hr)
    g, hl, hr = D("9.81"), D(1), D("0.1")
    r_lo, r_hi = residual(g, hl, hr, D("0.3961")), residual(g, hl, hr, D("0.3962"))
    hs = bisect_root(g, hl, hr)
    us = 2 * (sq(g * hl) - sq(g * hs))
    S = hs * us / (hs - hr)
    print(f"A1F-011: R(0.3961) = {r_lo:.3e} > 0, R(0.3962) = {r_hi:.3e} < 0; "
          f"h* = {hs:.8f}, u* = {us:.8f}, S = {S:.8f}")
    if not (r_lo > 0 > r_hi):
        fails += 1
    print(f"{a.trials} exact RH trials + {a.trials // 10} decimal star-state trials, {fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
