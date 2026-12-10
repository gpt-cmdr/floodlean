#!/usr/bin/env python3
"""Stage 1 falsifier for the A2A-001 Thacker statements.

Standard library only:  python -I domains/benchmark1d2d/falsify/thacker_decimal.py [--trials N]

sin and cos are evaluated by Taylor series at 60 digits; derivatives by central
differences with step 1e-15, so a true identity leaves a residual near 1e-28 and a false
one leaves O(eta) residuals. Checked: mass, x-momentum with the bed source term,
y-momentum, the shoreline circle, periodicity; and that the v1 reference (case < 2.0.0)
satisfies momentum but violates mass.
"""
from __future__ import annotations

import argparse
import random
from decimal import Decimal as D, getcontext

getcontext().prec = 60
PI = D("3.14159265358979323846264338327950288419716939937510582097494")


def sin(x: D) -> D:
    x = x % (2 * PI)
    term, s, n = x, x, 1
    while abs(term) > D(10) ** -58:
        term = -term * x * x / ((2 * n) * (2 * n + 1)); s += term; n += 1
    return s


def cos(x: D) -> D:
    return sin(x + PI / 2)


class Bowl:
    def __init__(self, h0, L, eta, g, v1=False):
        self.h0, self.L, self.eta, self.g, self.v1 = h0, L, eta, g, v1
        self.w = ((8 if v1 else 2) * g * h0).sqrt() / L

    def bed(self, x, y):
        return self.h0 * ((x * x + y * y) / self.L ** 2 - 1)

    def zs(self, t, x):
        c = cos(self.w * t)
        if self.v1:
            return self.eta / self.L * x * c
        return self.eta * self.h0 / self.L ** 2 * (2 * x * c - self.eta * c * c)

    def h(self, t, x, y):
        return self.zs(t, x) - self.bed(x, y)

    def u(self, t):
        s = sin(self.w * t)
        if self.v1:
            return -(self.g * self.eta / (self.w * self.L)) * s
        return -self.eta * self.w * s


def d(f, a, e=D(10) ** -15):
    return (f(a + e) - f(a - e)) / (2 * e)


def residuals(b: Bowl, t, x, y):
    mass = d(lambda s: b.h(s, x, y), t) + d(lambda xx: b.h(t, xx, y) * b.u(t), x)
    momx = (d(lambda s: b.h(s, x, y) * b.u(s), t)
            + d(lambda xx: b.h(t, xx, y) * b.u(t) ** 2 + b.g * b.h(t, xx, y) ** 2 / 2, x)
            + b.g * b.h(t, x, y) * d(lambda xx: b.bed(xx, y), x))
    momy = d(lambda yy: b.g * b.h(t, x, yy) ** 2 / 2, y) + b.g * b.h(t, x, y) * d(lambda yy: b.bed(x, yy), y)
    nonc = d(b.u, t) + b.g * d(lambda xx: b.zs(t, xx), x)
    return mass, momx, momy, nonc


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261209)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    fails, tol = 0, D(10) ** -20
    r = lambda lo, hi: D(rng.uniform(lo, hi)).quantize(D(10) ** -12)
    for _ in range(a.trials):
        h0, L, g = r(0.01, 2), r(0.5, 5), r(1, 20)
        eta = r(0.01, 0.4) * L
        t, x, y = r(0, 50), r(-1, 1) * L, r(-1, 1) * L
        b = Bowl(h0, L, eta, g)
        m, mx, my, nc = residuals(b, t, x, y)
        if max(abs(m), abs(mx), abs(my)) > tol:
            fails += 1; print("v2 residual", m, mx, my, h0, L, eta, g, t, x, y)
        c = cos(b.w * t)
        circle = h0 / L ** 2 * (L ** 2 - (x - eta * c) ** 2 - y ** 2)
        if abs(b.h(t, x, y) - circle) > tol:
            fails += 1; print("shoreline form")
        T = 2 * PI / b.w
        if abs(b.h(t + T, x, y) - b.h(t, x, y)) > D(10) ** -30 or abs(b.u(t + T) - b.u(t)) > D(10) ** -30:
            fails += 1; print("period")
        b1 = Bowl(h0, L, eta, g, v1=True)
        m1, _, _, nc1 = residuals(b1, b1 and PI / (2 * b1.w), L / 2, D(0))
        if abs(nc1) > tol:
            fails += 1; print("v1 momentum should hold", nc1)
        if abs(m1) < D(10) ** -6:
            fails += 1; print("v1 mass violation NOT detected", m1)
    b = Bowl(D("0.1"), D(1), D("0.05"), D("9.81"))
    print(f"A2A-001: omega = {b.w:.8f} rad/s, period = {2 * PI / b.w:.6f} s")
    print(f"{a.trials} trials, {fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
