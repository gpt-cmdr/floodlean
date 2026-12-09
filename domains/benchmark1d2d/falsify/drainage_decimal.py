#!/usr/bin/env python3
"""Stage 1 falsifier for the drainage statements A1D-001 (circular pipe) and A1D-003 (storage).

Standard library only:  python -I domains/benchmark1d2d/falsify/drainage_decimal.py

A1D-001. With theta = 2 arccos(1 - 2y/D), A = D^2 (theta - sin theta)/8, P = D theta/2, the cube of
A (A/P)^(2/3) is A^5/P^2 = const * G(theta), G = (theta - sin theta)^5 / theta^2, and
G' = (theta - sin theta)^4 f(theta) / theta^3 with f = 3 theta - 5 theta cos theta + 2 sin theta.
Checked on a fine grid: f > 0 on (0, 5 pi/3]; the Manning flow increases on (0, (2 + sqrt 3) D/4];
theta((2 + sqrt 3) D / 4) = 5 pi / 3; the flow at y/D = 1/4, 1/2, 3/4 and (2 + sqrt 3)/4 brackets
the case's 0.15, 0.5 and 1.0 m3/s as the Lean statements claim. Negative check: monotonicity
must FAIL on (0, 0.95 D] (the flow peaks near 0.938 D).

A1D-003. h(t) = (h0^(1-b) - (1-b) C t / A)^(1/(1-b)). Exact Fraction check for b = 1/2 with a
square h0: A h'(t) = -C sqrt(h) (h' from the closed form). Decimal check for random b in [0, 1):
the central difference of h matches -(C/A) h^b. Case numbers at 300 s.
"""
from __future__ import annotations

import math
import random
from decimal import Decimal as Dd, getcontext
from fractions import Fraction as F

getcontext().prec = 40


def flow(y, D=1.0, n=0.013, S=0.002):
    th = 2 * math.acos(1 - 2 * y / D)
    A = D * D * (th - math.sin(th)) / 8
    P = D * th / 2
    return A * (A / P) ** (2 / 3) * math.sqrt(S) / n


def main() -> int:
    fails = 0
    th1 = 5 * math.pi / 3
    for i in range(1, 200001):
        th = th1 * i / 200000
        f = 3 * th - 5 * th * math.cos(th) + 2 * math.sin(th)
        if not f > 0:
            fails += 1; print("f <= 0 at", th); break
    y1 = (2 + math.sqrt(3)) / 4
    if abs(2 * math.acos(1 - 2 * y1) - th1) > 1e-12:
        fails += 1; print("theta(yMono) != 5 pi / 3")
    prev = 0.0
    for i in range(1, 100001):
        q = flow(y1 * i / 100000)
        if not q > prev:
            fails += 1; print("flow not increasing at", y1 * i / 100000); break
        prev = q
    prev, dropped = 0.0, False
    for i in range(1, 100001):
        q = flow(0.95 * i / 100000)
        if q < prev:
            dropped = True
        prev = q
    if not dropped:
        fails += 1; print("FALSE: flow monotone up to 0.95 D was accepted")
    q14, q12, q34, qm = flow(0.25), flow(0.5), flow(0.75), flow(y1)
    if not (q14 < 0.15 and q12 > 0.5 and q34 < 1.0 and qm > 1.0):
        fails += 1; print("brackets", q14, q12, q34, qm)
    print(f"Q(D/4) = {q14:.6f}  Q(D/2) = {q12:.6f}  Q(3D/4) = {q34:.6f}  Q(yMono) = {qm:.6f}")

    rng = random.Random(20261209)
    for _ in range(20000):
        r0 = F(rng.randint(1, 999), rng.randint(1, 999))
        h0, A, C = r0 * r0, F(rng.randint(1, 999), rng.randint(1, 99)), F(rng.randint(1, 999), rng.randint(1, 99))
        te = 2 * A * r0 / C
        t = te * F(rng.randint(0, 999), 1000)
        r = r0 - C * t / (2 * A)          # sqrt(h)
        dh = 2 * r * (-C / (2 * A))       # d/dt r^2
        if A * dh != -C * r:
            fails += 1; print("storage ODE b=1/2", h0, A, C, t)
    for _ in range(2000):
        b = Dd(rng.randint(0, 999)) / 1000
        h0, A, C = Dd(rng.randint(1, 500)) / 100, Dd(rng.randint(1, 1000)), Dd(rng.randint(1, 100)) / 10
        te = A * h0 ** (1 - b) / ((1 - b) * C)
        t = te * Dd(rng.randint(1, 900)) / 1000
        H = lambda s: (h0 ** (1 - b) - (1 - b) * C * s / A) ** (1 / (1 - b))
        e = Dd("1e-12") * te
        num = (H(t + e) - H(t - e)) / (2 * e)
        if abs(num + C / A * H(t) ** b) > Dd("1e-8") * (C / A) * h0 ** b:
            fails += 1; print("storage ODE", b, h0, A, C, t, num, -C / A * H(t) ** b)
    s2 = Dd(2).sqrt()
    h300, q300 = (s2 - Dd("0.75")) ** 2, Dd("0.5") * (s2 - Dd("0.75"))
    if not (Dd("0.44115") < h300 < Dd("0.44125") and Dd("0.33205") < q300 < Dd("0.33215")):
        fails += 1; print("case 300 s", h300, q300)
    print(f"A1D-003 at 300 s: h = {h300:.6f} m, Q = {q300:.6f} m3/s; drain time = {400 * s2:.3f} s")
    print(f"{fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
