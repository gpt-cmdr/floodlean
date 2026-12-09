#!/usr/bin/env python3
"""Stage 1 falsifier for the drainage statements A1D-002 (surcharged pipes) and A1D-004 (pump).

Standard library only:  python -I domains/benchmark1d2d/falsify/drainage2_fraction.py

A1D-002. Full pipe, A = pi D^2/4, R = D/4. Exact Fractions, with R^(2/3) =: r free and
R^(4/3) = r^2: hf = n^2 Q^2 L / (A^2 r^2) satisfies (n Q / (A r))^2 = hf / L, so Manning's
Q = A r sqrt(hf/L) / n holds. Grade line: heads H_k = H_out + k hf, crowns z_k + D with
z_k = z_out + k s L; if hf >= s L and H_out >= z_out + D every head is at or above its crown,
and a counterexample with hf < s L must exist. Case numbers in 50-digit Decimal.

A1D-004. Pump curve (12 m, 0), (10 m, 0.08), (6 m, 0.15), clipped. The wet well
(A = 20 m2, Q_in = 0.1, outfall 10 m, invert 0) has h* = 8/7 and, from h0 = 1, the exact
transient h(t) = 8/7 - (1/7) exp(-t / tau), tau = 8000/7 s, while the head rise stays on the
(10, 6) segment. Checked: the equilibrium is the only depth on a fine grid where the pump passes
0.1; the transient satisfies A h' = Q_in - Q_pump(10 - h) (central differences); after 6 h
|h - h*| < 1e-8 m. A wrong time constant (tau = 1000 s) must fail the ODE.
"""
from __future__ import annotations

import random
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50


def pump_flow(H):
    if H >= 12:
        return D(0)
    if H >= 10:
        return (12 - H) * D("0.08") / 2
    if H >= 6:
        return D("0.08") + (10 - H) * D("0.07") / 4
    return D("0.15")


def main() -> int:
    fails = 0
    rng = random.Random(20261209)
    for _ in range(20000):
        n, Q, L, A, r = (F(rng.randint(1, 999), rng.randint(1, 999)) for _ in range(5))
        hf = n * n * Q * Q * L / (A * A * r * r)
        if (n * Q / (A * r)) ** 2 != hf / L:
            fails += 1; print("manning full pipe")
        s, Dd, zo = F(rng.randint(1, 99), 1000), F(rng.randint(1, 20), 10), F(rng.randint(0, 99))
        Ho = zo + Dd + F(rng.randint(0, 99), 10)
        if hf >= s * L and Ho >= zo + Dd:
            for k in range(8):
                if Ho + k * hf < zo + k * s * L + Dd:
                    fails += 1; print("crown", k)
    # counterexample when hf < s L
    hf, s, L, Dd, zo = F(1, 10), F(1, 100), F(100), F(1), F(0)
    Ho = zo + Dd
    if all(Ho + k * hf >= zo + k * s * L + Dd for k in range(8)):
        fails += 1; print("FALSE: crown lemma without hf >= s L accepted")
    pi = D("3.14159265358979323846264338327950288419716939937510")
    A2 = (pi * D("0.36") / 4) ** 2
    R43 = D("0.15") ** (D(4) / D(3))
    hfc = D("0.013") ** 2 * D("0.09") * 100 / (A2 * R43)
    if not (D("0.23871") < hfc < D("0.23873")):
        fails += 1; print("case hf", hfc)
    print(f"A1D-002: hf = {hfc:.8f} m per pipe, S0 depth = {1 + 5 * hfc:.6f} m")

    hstar = D(8) / 7
    for i in range(0, 300001):
        h = D(i) / 100000 - 1
        if h != hstar and pump_flow(10 - h) == D("0.1"):
            fails += 1; print("second equilibrium", h); break
    if abs(pump_flow(10 - hstar) - D("0.1")) > D("1e-45"):  # 8/7 is rounded in Decimal
        fails += 1; print("h* not an equilibrium", pump_flow(10 - hstar))
    tau = D(8000) / 7

    def h(t, tau=tau):
        return hstar - D(1) / 7 * (-t / tau).exp()

    bad_tau_caught = False
    for i in range(0, 2001):
        t = D(i) * 12
        e = D("1e-15")
        for tt, label in ((tau, "good"), (D(1000), "bad")):
            num = (h(t + e, tt) - h(t - e, tt)) / (2 * e)
            rhs = (D("0.1") - pump_flow(10 - h(t, tt))) / 20
            if abs(num - rhs) > D("1e-20"):
                if label == "good":
                    fails += 1; print("transient ODE", t)
                else:
                    bad_tau_caught = True
        if not (6 <= 10 - h(t) <= 10):
            fails += 1; print("left the segment", t)
    if not bad_tau_caught:
        fails += 1; print("FALSE: tau = 1000 s accepted")
    gap = abs(h(D(21600)) - hstar)
    if not gap < D("1e-8"):
        fails += 1; print("6 h gap", gap)
    print(f"A1D-004: h* = {hstar:.9f} m, |h(6 h) - h*| = {gap:.3e} m")
    print(f"{fails} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
