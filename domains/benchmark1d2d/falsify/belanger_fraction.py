#!/usr/bin/env python3
"""Stage 1 exact-rational falsifier for the A1F-020 Bélanger statements.

Standard library only:  python -I domains/benchmark1d2d/falsify/belanger_fraction.py [--trials N]

The square root in h2/h1 = (sqrt(1 + 8 Fr1^2) - 1)/2 is removed by choosing
s = sqrt(1 + 8 Fr1^2) as the free rational, so Fr1^2 = (s^2 - 1)/8 and every
quantity below is an exact Fraction. Each statement later proved in Lean is
checked here first, and two false statements are checked to fail (the
falsifier must be able to say no).
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction as F


def states(s: F, h1: F, g: F):
    fr1_sq = (s * s - 1) / 8
    q_sq = fr1_sq * g * h1 ** 3            # q^2 = Fr1^2 g h1^3
    h2 = h1 * (s - 1) / 2                  # Bélanger
    return fr1_sq, q_sq, h2


def momentum(h: F, q_sq: F, g: F) -> F:      # specific force per unit width
    return q_sq / h + g * h * h / 2


def energy(h: F, q_sq: F, g: F) -> F:        # specific energy (head)
    return h + q_sq / (2 * g * h * h)


def check(s: F, h1: F, g: F) -> list[str]:
    bad = []
    fr1_sq, q_sq, h2 = states(s, h1, g)
    if momentum(h1, q_sq, g) != momentum(h2, q_sq, g):
        bad.append("momentum not conserved")
    loss = energy(h1, q_sq, g) - energy(h2, q_sq, g)
    if loss != (h2 - h1) ** 3 / (4 * h1 * h2):
        bad.append("energy-loss identity")
    if (fr1_sq > 1) != (h2 > h1):
        bad.append("Fr1 > 1 iff h2 > h1")
    fr2_sq = q_sq / (g * h2 ** 3)
    if fr1_sq > 1 and not fr2_sq < 1:
        bad.append("Fr2 < 1 when Fr1 > 1")
    if fr1_sq > 1 and not loss > 0:
        bad.append("positive loss when Fr1 > 1")
    # Uniqueness: g/2 h^3 - M h + q^2 has roots h1, h2, -(h1 + h2).
    M = momentum(h1, q_sq, g)
    for r in (h1, h2, -(h1 + h2)):
        if g / 2 * r ** 3 - M * r + q_sq != 0:
            bad.append("cubic root set")
    # Froude relation used by the case: Fr2^2 = 8 Fr1^2 / (s - 1)^3
    if fr2_sq != 8 * fr1_sq / (s - 1) ** 3:
        bad.append("Fr2 closed form")
    return bad


def must_fail(s: F, h1: F, g: F) -> list[str]:
    """Statements that are false; the falsifier must reject them."""
    fr1_sq, q_sq, h2 = states(s, h1, g)
    wrong = []
    if fr1_sq != 1 and energy(h1, q_sq, g) == energy(h2, q_sq, g):
        wrong.append("energy conserved across the jump")
    if fr1_sq != 1 and h2 == h1 * s / 2:
        wrong.append("h2 = h1 sqrt(1+8Fr^2)/2")
    return wrong


def rand_pos(rng, lo=1, hi=10 ** 6):
    return F(rng.randint(lo, hi), rng.randint(lo, hi))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    failures = 0
    for i in range(a.trials):
        s = 1 + rand_pos(rng)            # s > 1 so Fr1^2 > 0 and h2 > 0
        h1, g = rand_pos(rng), rand_pos(rng)
        bad = check(s, h1, g)
        if bad:
            failures += 1
            print("COUNTEREXAMPLE", s, h1, g, bad)
        if must_fail(s, h1, g):
            print("FALSE STATEMENT ACCEPTED", s, h1, g)
            failures += 1
    # The case's own numbers (A1F-020: Fr1 = 2.5, h1 = 0.2 m, g = 9.81).
    import math
    fr1, h1f, gf = 2.5, 0.2, 9.81
    ratio = (math.sqrt(1 + 8 * fr1 ** 2) - 1) / 2
    print(f"A1F-020: h2/h1 = {ratio:.6f}, h2 = {h1f * ratio:.6f} m, "
          f"u1 = {fr1 * math.sqrt(gf * h1f):.6f} m/s, q = {fr1 * math.sqrt(gf * h1f) * h1f:.6f} m2/s")
    print(f"{a.trials} exact trials, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
