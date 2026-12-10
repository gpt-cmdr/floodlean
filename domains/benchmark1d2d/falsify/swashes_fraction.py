#!/usr/bin/env python3
"""Stage 1 falsifier for the SWASHES bump statements (A1F-040 to A1F-043).

Standard library only:  python -I domains/benchmark1d2d/falsify/swashes_fraction.py [--trials N]

Exact part: choosing the critical depth hc and g as free rationals (q^2 = g hc^3) makes the
Bernoulli head E(h) = q^2/(2 g h^2) + h rational. Checked exactly: E(h) - 3 hc/2 =
(h - hc)^2 (2 h + hc) / (2 h^2) >= 0; E strictly decreasing on (0, hc] and increasing on
[hc, oo); the brackets [hc, H] (subcritical) and [sqrt(q^2/(2 g H)), hc] (supercritical, here
squared) contain a sign change whenever H > 3 hc / 2. A wrong minimum (E(hc) = hc) must be
rejected. The case numbers use 50-digit decimals.
"""
from __future__ import annotations

import argparse
import random
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50


def E(qsq, g, h):
    return qsq / (2 * g * h * h) + h


def rpos(rng, lo=1, hi=10 ** 4):
    return F(rng.randint(lo, hi), rng.randint(lo, hi))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    fails = 0
    for _ in range(a.trials):
        g, hc = rpos(rng), rpos(rng)
        qsq = g * hc ** 3
        h = rpos(rng)
        if E(qsq, g, h) - 3 * hc / 2 != (h - hc) ** 2 * (2 * h + hc) / (2 * h * h):
            fails += 1; print("min identity", g, hc, h)
        if E(qsq, g, hc) == hc:
            fails += 1; print("FALSE minimum accepted")
        x, y = sorted((hc * rpos(rng, 1, 999) / 1000, hc * rpos(rng, 1, 999) / 1000))
        if x < y and not E(qsq, g, x) > E(qsq, g, y):
            fails += 1; print("not decreasing below hc", g, hc, x, y)
        x, y = sorted((hc * (1 + rpos(rng)), hc * (1 + rpos(rng))))
        if x < y and not E(qsq, g, x) < E(qsq, g, y):
            fails += 1; print("not increasing above hc", g, hc, x, y)
        H = 3 * hc / 2 * (1 + rpos(rng))
        if not (E(qsq, g, hc) < H < E(qsq, g, H)):
            fails += 1; print("subcritical bracket", g, hc, H)
        s_sq = qsq / (2 * g * H)          # h_s^2 with h_s = sqrt(q^2/(2 g H)); E(h_s) = H + h_s > H
        if not s_sq < hc * hc:
            fails += 1; print("supercritical bracket below hc", g, hc, H)
    # A1F-040: q = 4.42, h_out = 2, g = 9.81
    g, q = D("9.81"), D("4.42")
    qsq = q * q
    hc = (qsq / g) ** (D(1) / 3)
    H = E(qsq, g, D(2))
    lo, hi = E(qsq, g, D("1.707")), E(qsq, g, D("1.708"))
    ok40 = (D("1.5") * hc < H - D("0.2")) and lo < H - D("0.2") < hi and hc < D("1.2582")
    print(f"A1F-040: hc = {hc:.6f}, 1.5 hc = {D('1.5') * hc:.6f} < H - 0.2 = {H - D('0.2'):.6f}; "
          f"E(1.707) = {lo:.6f} < H - 0.2 < E(1.708) = {hi:.6f}: crest depth in (1.707, 1.708)")
    if not ok40:
        fails += 1
    # A1F-043: bump > 0.1 exactly on (10 - sqrt 2, 10 + sqrt 2)
    for xv in (D(10) - D(2).sqrt() + D("1e-30"), D(10) + D(2).sqrt() - D("1e-30")):
        if not D("0.2") - D("0.05") * (xv - 10) ** 2 > D("0.1"):
            fails += 1; print("shoreline")
    print(f"{a.trials} exact trials, {fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
