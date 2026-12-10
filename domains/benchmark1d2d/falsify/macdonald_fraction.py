#!/usr/bin/env python3
"""Stage 1 falsifier for the MacDonald M1 statements (A1F-001).

Standard library only:  python -I domains/benchmark1d2d/falsify/macdonald_fraction.py [--trials N]

Exact part (Fractions). With the manufactured bed slope
    zb'(x) = -(1 - Fr^2) h' - Sf(h),   Fr^2 = Q^2 / (g B^2 h^3),
the steady rectangular-channel momentum equation
    d/dx (Q^2 / (B h) + g B h^2 / 2) = -g B h (zb' + Sf)
holds for any h > 0 and any h' (the left side is -Q^2 h'/(B h^2) + g B h h'). Sf is treated as
an independent rational because the momentum identity is linear in it. Checked: the identity,
the GVF form, and that a different friction coefficient (Sf' != Sf, Q != 0) breaks it.

Decimal part (50 digits): the A1F-001 numbers. href^3 = 4/g; href < h(x) <= 1.5 href;
Fr^2 < 1/100 on a fine grid and in the worst case h = href; h(1000) lies in
(0.7483235, 0.7483236), so it rounds to the 0.748324 of inputs/params.json.
The true grid maximum is about 0.00973 (at x = 0 and x = 1000), so a
wrong bound Fr^2 < 0.0097 must be rejected.
"""
from __future__ import annotations

import argparse
import random
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50


def rpos(rng, lo=1, hi=10 ** 4):
    return F(rng.randint(lo, hi), rng.randint(lo, hi))


def rsign(rng):
    return rpos(rng) * rng.choice((-1, 1))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    fails = 0
    for _ in range(a.trials):
        g, B, h = rpos(rng), rpos(rng), rpos(rng)
        Q, dh, Sf = rsign(rng), rsign(rng), rpos(rng)
        Fr2 = Q * Q / (g * B * B * h ** 3)
        dzb = -(1 - Fr2) * dh - Sf
        lhs = -Q * Q * dh / (B * h * h) + g * B * h * dh
        if lhs != -g * B * h * (dzb + Sf):
            fails += 1; print("momentum", g, B, h, Q, dh, Sf)
        if (1 - Fr2) * dh != -dzb - Sf:
            fails += 1; print("gvf", g, B, h, Q, dh, Sf)
        Sf2 = Sf + rsign(rng)
        if Sf2 != Sf and lhs == -g * B * h * (dzb + Sf2):
            fails += 1; print("mismatched friction accepted")

    g, L, amp, k = D("9.81"), D(1000), D("0.5"), D(16)
    href = (D(4) / g) ** (D(1) / D(3))
    q = D("0.2")
    if abs(href ** 3 * g - 4) > D("1e-45"):
        fails += 1; print("href^3 != 4/g")

    def h(x):
        return href * (1 + amp * (-k * (x / L - D("0.5")) ** 2).exp())

    worst = D(0)
    for i in range(0, 100001):
        x = D(i) / 100
        hx = h(x)
        if not (href < hx <= href * (1 + amp)):
            fails += 1; print("depth bounds", x)
        worst = max(worst, q * q / (g * hx ** 3))
    if not worst < D(1) / 100:
        fails += 1; print("Fr^2 bound", worst)
    if worst < D("0.0097"):
        fails += 1; print("FALSE tighter bound Fr^2 < 0.0097 accepted")
    hL = h(L)
    if not D("0.7483235") < hL < D("0.7483236"):
        fails += 1; print("downstream depth", hL)
    print(f"max Fr^2 on grid = {worst:.12f}  h(1000) = {hL:.10f}  href = {href:.10f}")
    print(f"{a.trials} exact trials, {fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
