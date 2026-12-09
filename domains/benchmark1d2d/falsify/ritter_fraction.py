#!/usr/bin/env python3
"""Stage 1 exact-rational falsifier for the A1F-010 Ritter statements.

Standard library only:  python -I domains/benchmark1d2d/falsify/ritter_fraction.py [--trials N]

c0 = sqrt(g h0) is removed by choosing c0 and g as the free rationals (h0 = c0^2 / g).
In the rarefaction, with xi = (x - x0)/t:
    h = (2 c0 - xi)^2 / (9 g),   u = 2 (xi + c0) / 3.
PDE residuals are checked with exact central differences: h and h u are rational in
(t, x), so the residual of a true identity is O(d^2) and must shrink about 100-fold when
d shrinks 10-fold; a false identity leaves an O(1) residual. Volumes use Simpson's rule,
which is exact for the quadratic h. False statements are checked to be rejected.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as F


def H(t, x, c0, g, x0):
    xi = (x - x0) / t
    return (2 * c0 - xi) ** 2 / (9 * g)


def U(t, x, c0, g, x0):
    xi = (x - x0) / t
    return 2 * (xi + c0) / 3


def residuals(t, x, c0, g, x0, d):
    def ddt(f):
        return (f(t + d, x) - f(t - d, x)) / (2 * d)

    def ddx(f):
        return (f(t, x + d) - f(t, x - d)) / (2 * d)
    h = lambda tt, xx: H(tt, xx, c0, g, x0)
    q = lambda tt, xx: H(tt, xx, c0, g, x0) * U(tt, xx, c0, g, x0)
    flux = lambda tt, xx: q(tt, xx) * U(tt, xx, c0, g, x0) + g * H(tt, xx, c0, g, x0) ** 2 / 2
    mass = ddt(h) + ddx(q)
    mom = ddt(q) + ddx(flux)
    wrong = ddt(q) + ddx(lambda tt, xx: q(tt, xx) * U(tt, xx, c0, g, x0))   # drops the pressure term
    return mass, mom, wrong


def simpson(f, a, b):
    return (b - a) / 6 * (f(a) + 4 * f((a + b) / 2) + f(b))


def rpos(rng, lo=1, hi=10 ** 4):
    return F(rng.randint(lo, hi), rng.randint(lo, hi))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    fails = 0
    for _ in range(a.trials):
        c0, g, t, x0 = rpos(rng), rpos(rng), rpos(rng), F(rng.randint(-10 ** 4, 10 ** 4), rng.randint(1, 100))
        h0 = c0 * c0 / g
        s = F(rng.randint(1, 999), 1000)                 # strictly inside the fan
        xi = -c0 + s * 3 * c0
        x = x0 + xi * t
        d1, d2 = t / 10 ** 4, t / 10 ** 5
        m1, p1, w1 = residuals(t, x, c0, g, x0, d1)
        m2, p2, w2 = residuals(t, x, c0, g, x0, d2)
        for name, r1, r2 in (("mass", m1, m2), ("momentum", p1, p2)):
            if r1 != 0 and not abs(r2) * 50 < abs(r1):
                fails += 1
                print("PDE residual does not shrink:", name, c0, g, t, x0, s)
        # A false identity's residual does not shrink with d (here: momentum without g h^2/2).
        if w1 == 0 or abs(w2) * 50 < abs(w1):
            fails += 1
            print("FALSE momentum flux (no pressure) accepted", c0, g, t, x0, s)
        # tail, front, Riemann invariant (u + 2 sqrt(g h) with sqrt(g h) = (2 c0 - xi)/3 >= 0)
        if H(t, x0 - c0 * t, c0, g, x0) != h0 or U(t, x0 - c0 * t, c0, g, x0) != 0:
            fails += 1; print("tail mismatch")
        if H(t, x0 + 2 * c0 * t, c0, g, x0) != 0 or U(t, x0 + 2 * c0 * t, c0, g, x0) != 2 * c0:
            fails += 1; print("front mismatch")
        sq = (2 * c0 - xi) / 3
        if sq * sq != g * H(t, x, c0, g, x0):
            fails += 1; print("sqrt(g h) form")
        if U(t, x, c0, g, x0) + 2 * sq != 2 * c0:
            fails += 1; print("Riemann invariant")
        # volume beyond x (x0 <= x <= front): t (2 c0 - xi)^3 / (27 g)
        xd = x0 + F(rng.randint(0, 1000), 1000) * 2 * c0 * t
        xid = (xd - x0) / t
        vol = simpson(lambda z: H(t, z, c0, g, x0), xd, x0 + 2 * c0 * t)
        if vol != t * (2 * c0 - xid) ** 3 / (27 * g):
            fails += 1; print("volume beyond x")
        # volume front: with a^3 = frac, the water beyond x0 + 2 c0 t (1 - a) is frac * total
        acube = F(rng.randint(1, 1000), 1000)
        frac = acube ** 3
        total = simpson(lambda z: H(t, z, c0, g, x0), x0, x0 + 2 * c0 * t)
        beyond = simpson(lambda z: H(t, z, c0, g, x0), x0 + 2 * c0 * t * (1 - acube), x0 + 2 * c0 * t)
        if beyond != frac * total or total != 8 * t * c0 ** 3 / (27 * g):
            fails += 1; print("volume front")
    import math
    c0f = math.sqrt(9.81)
    print(f"A1F-010 at t = 60 s: front {1000 + 2 * c0f * 60:.4f} m, "
          f"5 % volume front {1000 + 2 * c0f * 60 * (1 - 0.05 ** (1 / 3)):.4f} m")
    print(f"{a.trials} exact trials, {fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
