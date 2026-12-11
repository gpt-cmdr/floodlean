#!/usr/bin/env python3
"""Standalone deterministic L1 MODEL-LEVEL probes for domains/subdomain_interface.

Claim rung: these are standalone model probes (exact `fractions.Fraction` arithmetic plus a few
labelled IEEE-754 float magnitude probes) of the mathematical models frozen in
`FloodLeanSubdomainInterface/Spec/`. They are NOT compiled-engine L2 differential tests: no
hydraulic engine binary is executed here. Compiled-engine L2 parity remains pending.

Each probe is named in an Abstraction & Placeholder Ledger row of a `Spec/*.lean` header.
Run with:  PYTHONDONTWRITEBYTECODE=1 python -I -B domains/subdomain_interface/probes/probe_subdomain_interface.py
Standard library only; fixed seeds; exit code 0 iff every probe passes.
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr

RESULTS: list[tuple[str, bool, str]] = []


def record(name: str, ok: bool, detail: str) -> None:
    RESULTS.append((name, ok, detail))
    print("[%s] %s: %s" % ("PASS" if ok else "FAIL", name, detail))


# ---------------------------------------------------------------- exact linear-algebra helpers

def solve_exact(A: list[list[Fr]], rhs: list[Fr]) -> list[Fr]:
    """Gauss-Jordan elimination with exact Fractions (partial pivot on first nonzero)."""
    n = len(A)
    M = [row[:] + [rhs[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        M[col] = [v / p for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def thomas(sub, diag, sup, rhs):
    """Tridiagonal solve (works for Fractions and floats)."""
    n = len(diag)
    c = [0] * n
    d = [0] * n
    c[0] = sup[0] / diag[0] if n > 1 else 0
    d[0] = rhs[0] / diag[0]
    for i in range(1, n):
        m = diag[i] - sub[i] * c[i - 1]
        c[i] = sup[i] / m if i < n - 1 else 0
        d[i] = (rhs[i] - sub[i] * d[i - 1]) / m
    x = [0] * n
    x[-1] = d[-1]
    for i in range(n - 2, -1, -1):
        x[i] = d[i] - c[i] * x[i + 1]
    return x


def laplace_dirichlet(left, right, n_interior):
    """Exact FD solve of -u'' = 0 with Dirichlet ends; returns node values incl. ends."""
    if n_interior == 0:
        return [left, right]
    sub = [Fr(-1)] * n_interior
    diag = [Fr(2)] * n_interior
    sup = [Fr(-1)] * n_interior
    rhs = [Fr(0)] * n_interior
    rhs[0] += left
    rhs[-1] += right
    return [left] + thomas(sub, diag, sup, rhs) + [right]


def rho(a: Fr, b: Fr) -> Fr:
    return a * (1 - b) / (b * (1 - a))


# ---------------------------------------------------------------- InterfaceFluxConservation

def build_partitioned_mesh(rng: random.Random, nx=6, ny=5, nsub=3):
    cells = [(i, j) for j in range(ny) for i in range(nx)]
    idx = {c: k for k, c in enumerate(cells)}
    part = [min(i * nsub // nx, nsub - 1) for (i, j) in cells]  # vertical strip subdomains
    n = len(cells)
    q = [[Fr(0)] * n for _ in range(n)]
    for (i, j) in cells:
        for (di, dj) in ((1, 0), (0, 1)):
            nb = (i + di, j + dj)
            if nb in idx:
                a, b = idx[(i, j)], idx[nb]
                f = Fr(rng.randint(-50, 50), rng.randint(1, 20))
                q[a][b] = f
                q[b][a] = -f
    return n, part, q


def probe_if_skew_conservation_exact():
    rng = random.Random(20261210)
    n, part, q = build_partitioned_mesh(rng)
    V = [Fr(rng.randint(10, 100), rng.randint(1, 7)) for _ in range(n)]
    b = [Fr(rng.randint(-5, 5), rng.randint(1, 9)) for _ in range(n)]
    dt = Fr(3, 7)
    Vn = [V[i] + dt * (b[i] - sum(q[i])) for i in range(n)]
    glob = sum(Vn) - sum(V) - dt * sum(b)
    subs = sorted(set(part))
    cells = {s: [i for i in range(n) if part[i] == s] for s in subs}
    Q = {(s, t): sum(q[i][j] for i in cells[s] for j in cells[t]) for s in subs for t in subs}
    bal_err = max(abs(sum(Vn[i] - V[i] for i in cells[s])
                      - dt * (sum(b[i] for i in cells[s]) - sum(Q[(s, t)] for t in subs if t != s)))
                  for s in subs)
    anti = max(abs(Q[(s, t)] + Q[(t, s)]) for s in subs for t in subs)
    cancel = sum(Q.values())
    iface = sum(abs(Q[(s, t)]) for s in subs for t in subs if s != t)
    ok = glob == 0 and bal_err == 0 and anti == 0 and cancel == 0 and iface > 0
    record("probe_if_skew_conservation_exact", ok,
           "%d cells / %d subdomains: global defect=%s, max subdomain-balance defect=%s, "
           "max |Q_st+Q_ts|=%s, sum Q=%s, total |interface flux|=%s (exact Fractions)"
           % (n, len(subs), glob, bal_err, anti, cancel, float(iface)))


def probe_if_nonskew_interface_mass_creation():
    # IF.10 replica: cell 0 books outflow 1 toward cell 1, cell 1 books nothing.
    q = [[Fr(0), Fr(1)], [Fr(0), Fr(0)]]
    Vn = [0 + 1 * (0 - sum(q[i])) for i in range(2)]
    ex = sum(Vn)
    # Mismatched interface: subdomain B evaluates the interface flux from lagged data.
    rng = random.Random(7)
    n, part, q = build_partitioned_mesh(rng)
    qb = [row[:] for row in q]
    defect_expected = Fr(0)
    for i in range(n):
        for j in range(n):
            if part[i] == 0 and part[j] == 1 and q[i][j] != 0:
                lag = q[i][j] * Fr(9, 10)  # B's lagged estimate of the same face flux
                qb[j][i] = -lag
                defect_expected += q[i][j] - lag
    dt = Fr(1, 2)
    V = [Fr(5)] * n
    Vn2 = [V[i] + dt * (0 - sum(qb[i])) for i in range(n)]
    defect = sum(Vn2) - sum(V)
    ok = ex == -1 and defect == -dt * defect_expected and defect != 0
    record("probe_if_nonskew_interface_mass_creation", ok,
           "IF.10 replica total volume=%s (expected -1); lagged-interface mesh mass defect=%s "
           "= -dt*sum(q_A - q_B lag) (nonzero; skew-symmetry is needed to guarantee pairwise cancellation)" % (ex, float(defect)))


def probe_if_async_dt_interface_defect():
    # Subdomain A sub-cycles 2 half steps with interface flux q0 then q1; B takes one full step
    # with q0. Without a flux register the interface books different volumes on both sides.
    q0, q1, dt = Fr(2), Fr(3), Fr(1)
    V_A0, V_B0 = Fr(10), Fr(10)
    out_A = dt / 2 * q0 + dt / 2 * q1
    in_B_unreg = dt * q0
    defect = (V_A0 - out_A) + (V_B0 + in_B_unreg) - (V_A0 + V_B0)
    # Bookkeeping illustration: B applies the separately accumulated register volume from A's two substeps.
    reg_volume = Fr(0)
    for q_sub in (q0, q1):
        reg_volume += (dt / 2) * q_sub
    V_A1 = V_A0 - out_A
    V_B1 = V_B0 + reg_volume
    defect_reg = (V_A1 + V_B1) - (V_A0 + V_B0)
    ok = defect == Fr(-1, 2) and defect_reg == 0
    record("probe_if_async_dt_interface_defect", ok,
           "sub-cycled interface without flux register: mass defect=%s (= dt/2*(q0-q1)); "
           "with separately accumulated time-integrated register: %s (outside L1 model: single shared dt)"
           % (defect, defect_reg))


def probe_if_dry_clamp_mass_defect():
    V = [Fr(1, 10), Fr(1)]
    q = [[Fr(0), Fr(3, 10)], [Fr(-3, 10), Fr(0)]]
    dt = Fr(1)
    Vn = [V[i] + dt * (0 - sum(q[i])) for i in range(2)]
    pre = sum(Vn) - sum(V)
    Vc = [max(Fr(0), v) for v in Vn]
    post = sum(Vc) - sum(V)
    ok = pre == 0 and post == Fr(1, 5) and Vn[0] == Fr(-1, 5)
    record("probe_if_dry_clamp_mass_defect", ok,
           "skew update conserves exactly (defect=%s) but leaves V0=%s; positivity clamp creates "
           "mass %s = |clamped volume| (magnitude outside the L1 model)" % (pre, Vn[0], post))


# ---------------------------------------------------------------- OneWaySubdomainMonotonicity

def random_monotone_operator(rng, n, gamma):
    A = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and (abs(i - j) == 1 or rng.random() < 0.2):
                A[i][j] = -Fr(rng.randint(1, 9), rng.randint(1, 4))
        A[i][i] = -sum(A[i][j] for j in range(n) if j != i) + gamma + Fr(rng.randint(0, 3), 5)
    return A


def matvec(A, x):
    return [sum(a * v for a, v in zip(row, x)) for row in A]


def probe_ow_mmatrix_comparison_exact():
    rng = random.Random(42)
    n, m = 8, 3
    gamma = Fr(1, 2)
    worst_ratio = Fr(0)
    sign_ok = True
    for trial in range(20):
        A = random_monotone_operator(rng, n, gamma)
        B = [[Fr(rng.randint(0, 3), 2) if rng.random() < 0.4 else Fr(0) for _ in range(m)]
             for _ in range(n)]
        beta = max(sum(row) for row in B)
        r = [Fr(rng.randint(-5, 5)) for _ in range(n)]
        g1 = [Fr(rng.randint(0, 10), 3) for _ in range(m)]
        d = [Fr(rng.randint(0, 6), 5) for _ in range(m)]
        g2 = [a + b for a, b in zip(g1, d)]
        delta = max(d)
        h1 = solve_exact(A, [ri + bi for ri, bi in zip(r, matvec(B, g1))])
        h2 = solve_exact(A, [ri + bi for ri, bi in zip(r, matvec(B, g2))])
        rise = [b - a for a, b in zip(h1, h2)]
        bound = beta * delta / gamma
        if min(rise) < 0 or max(rise) > bound:
            sign_ok = False
        if bound > 0:
            worst_ratio = max(worst_ratio, max(rise) / bound)
    record("probe_ow_mmatrix_comparison_exact", sign_ok,
           "20 random 8x8 monotone Z-matrices (row sums >= 1/2), B >= 0, dhG >= 0: "
           "0 <= dh <= beta*delta/gamma held in all trials; max(dh)/bound = %.4f (exact)"
           % float(worst_ratio))


def probe_ow_perturbation_magnitude_bound():
    # Magnitude companion of OW.4: the bound beta*delta/gamma is attained when A = gamma*I
    # and B rows sum to beta; it blows up as gamma -> 0 (near-singular storage term).
    rows = []
    ok = True
    for k in range(0, 7):
        gamma = Fr(1, 10 ** k)
        n = 4
        A = [[(2 + gamma if i == j else (Fr(-1) if abs(i - j) == 1 else Fr(0)))
              for j in range(n)] for i in range(n)]
        # make first/last row sums equal gamma too (closed reach with storage gamma)
        A[0][0] = 1 + gamma
        A[n - 1][n - 1] = 1 + gamma
        B = [[Fr(1, 4)] for _ in range(n)]
        beta, delta = Fr(1, 4), Fr(1, 100)
        rise = solve_exact(A, [b[0] * delta for b in B])
        bound = beta * delta / gamma
        tight = max(rise) / bound
        ok &= min(rise) >= 0 and max(rise) <= bound and tight == Fr(1)
        rows.append("gamma=1e-%d: max dh=%.3e bound=%.3e ratio=%s" % (k, float(max(rise)),
                                                                     float(bound), tight))
    record("probe_ow_perturbation_magnitude_bound", ok,
           "uniform-coupling reach (A row sums = gamma): " + "; ".join(rows[:2] + rows[-1:])
           + " -> bound is attained exactly (ratio == 1 asserted) and scales as 1/gamma")


def probe_ow_nonmonotone_operator_falsifier():
    # Positive off-diagonal (non-Z) operator with positive row sums: comparison fails.
    A = [[Fr(1), Fr(1, 2)], [Fr(0), Fr(1)]]
    B = [[Fr(0)], [Fr(1)]]
    h = solve_exact(A, [B[0][0] * 1, B[1][0] * 1])
    ok = h[0] < 0 < h[1]
    record("probe_ow_nonmonotone_operator_falsifier", ok,
           "A=[[1,1/2],[0,1]] (row sums > 0, but A_01 > 0 breaks the Z-sign): dhG=+1 gives "
           "dh=(%s, %s); an interface rise LOWERS cell 0, so the M-matrix hypothesis is load-bearing"
           % (h[0], h[1]))


def upstream_reach(n, coupling, hD, hU=Fr(2)):
    """1D upstream subdomain: n cells, unit conductances, storage 1/10, upstream Dirichlet hU,
    downstream interface coupling weight `coupling` to stage hD (zero = free outflow)."""
    A = [[Fr(0)] * n for _ in range(n)]
    rhs = [Fr(1, 10)] * n
    for i in range(n):
        A[i][i] = Fr(1, 10)
        if i > 0:
            A[i][i] += 1
            A[i][i - 1] -= 1
        else:
            A[i][i] += 1
            rhs[i] += hU
        if i < n - 1:
            A[i][i] += 1
            A[i][i + 1] -= 1
    A[n - 1][n - 1] += coupling
    rhs[n - 1] += coupling * hD
    return solve_exact(A, rhs)


def probe_ow_froude_threshold_sweep():
    kappa = Fr(1)
    c = Fr(1)
    rows = []
    ok = True
    for u in [Fr(1, 2), Fr(9, 10), Fr(99, 100), Fr(1), Fr(101, 100), Fr(3, 2)]:
        w = kappa * max(Fr(0), c - u)
        h_lo = upstream_reach(6, w, Fr(0))
        h_hi = upstream_reach(6, w, Fr(3))
        sens = max(abs(a - b) for a, b in zip(h_lo, h_hi))
        sup = u >= c
        ok &= (sens == 0) == sup
        rows.append("Fr=%s sens=%.3e" % (u / c, float(sens)))
    record("probe_ow_froude_threshold_sweep", ok,
           "upstream stage sensitivity to a 3 m downstream stage change: " + ", ".join(rows)
           + " -> exactly 0 iff Fr >= 1 (OW.8/OW.9), positive for every subcritical Fr")


# ---------------------------------------------------------------- SchwarzOverlapContraction

def schwarz_homogeneous(N, ia, ib, g0, sweeps):
    """Discrete alternating Schwarz for -u''=0, u(0)=u(1)=0 on grid N; returns interface traces."""
    traces = [g0]
    g = g0
    for _ in range(sweeps):
        u1 = laplace_dirichlet(Fr(0), g, ib - 1)          # nodes 0..ib
        ga = u1[ia]
        u2 = laplace_dirichlet(ga, Fr(0), N - ia - 1)      # nodes ia..N
        g = u2[ib - ia]
        traces.append(g)
    return traces


def probe_sc_discrete_schwarz_rate_exact():
    N, ia, ib = 30, 10, 20
    a, b = Fr(ia, N), Fr(ib, N)
    tr = schwarz_homogeneous(N, ia, ib, Fr(1), 8)
    ratios = {tr[k + 1] / tr[k] for k in range(8)}
    ok = ratios == {rho(a, b)} and rho(a, b) == Fr(1, 4)
    record("probe_sc_discrete_schwarz_rate_exact", ok,
           "FD Laplace N=30, overlap [10/30, 20/30]: every sweep ratio g_(k+1)/g_k = %s; "
           "Lean rho = a(1-b)/(b(1-a)) = %s; g_8 = %s (exact)"
           % (sorted(ratios), rho(a, b), tr[-1]))


def probe_sc_overlap_width_sweep():
    N = 40
    rows = []
    prev = None
    ok = True
    for half in [0, 1, 2, 4, 8, 12]:
        ia, ib = 20 - half, 20 + half
        if half == 0:
            tr = schwarz_homogeneous(N, ia, ib, Fr(1), 5)
            stalled = all(t == 1 for t in tr)
            ok &= stalled and rho(Fr(ia, N), Fr(ib, N)) == 1
            rows.append("w=0: rho=1, |g_5|=%s (no contraction)" % tr[-1])
            continue
        r = rho(Fr(ia, N), Fr(ib, N))
        tr = schwarz_homogeneous(N, ia, ib, Fr(1), 3)
        ok &= tr[1] == r
        if prev is not None:
            ok &= r < prev
        prev = r
        k = 0
        val = Fr(1)
        while val > Fr(1, 10 ** 10):
            val *= r
            k += 1
        rows.append("w=%d/40: rho=%.4f sweeps_to_1e-10=%d" % (2 * half, float(r), k))
    record("probe_sc_overlap_width_sweep", ok,
           "centered nested overlaps at x=1/2: " + "; ".join(rows)
           + " -> rho strictly decreasing under nested widening (SC.9-SC.12)")


def nonlinear_step_residual(h_old, h, left, right, dt, dx):
    n = len(h_old)
    full = [left] + h + [right]
    K = [((full[i] + full[i + 1]) / 2) ** (5.0 / 3.0) for i in range(n + 1)]
    lam = dt / dx ** 2
    max_res = 0.0
    for i in range(n):
        r = (h[i] - h_old[i]) - lam * (K[i + 1] * (full[i + 2] - full[i + 1]) - K[i] * (full[i + 1] - full[i]))
        max_res = max(max_res, abs(r))
    return max_res


def nonlinear_step_solve(h_old, left, right, dt, dx, tol=1e-14, maxit=200):
    """Implicit-Euler diffusive-wave step (h - h_old)/dt = (K(h) h_x)_x, K(h) = h^(5/3),
    Dirichlet ends; Picard iteration with lagged face conductance. Returns (h, converged, res)."""
    n = len(h_old)
    h = list(h_old)
    for _ in range(maxit):
        full = [left] + h + [right]
        K = [((full[i] + full[i + 1]) / 2) ** (5.0 / 3.0) for i in range(n + 1)]
        sub = [0.0] * n
        diag = [0.0] * n
        sup = [0.0] * n
        rhs = [0.0] * n
        lam = dt / dx ** 2
        for i in range(n):
            diag[i] = 1 + lam * (K[i] + K[i + 1])
            rhs[i] = h_old[i]
            if i > 0:
                sub[i] = -lam * K[i]
            else:
                rhs[i] += lam * K[i] * left
            if i < n - 1:
                sup[i] = -lam * K[i + 1]
            else:
                rhs[i] += lam * K[i + 1] * right
        hn = thomas(sub, diag, sup, rhs)
        if max(abs(a - b) for a, b in zip(hn, h)) < tol:
            return hn, True, nonlinear_step_residual(h_old, hn, left, right, dt, dx)
        h = hn
    return h, False, nonlinear_step_residual(h_old, h, left, right, dt, dx)


def probe_sc_nonlinear_diffusive_wave_rate():
    N, ia, ib = 40, 16, 24
    dx, dt = 1.0 / N, 0.05
    x = [i / N for i in range(N + 1)]
    h_old_full = [1.5 - 0.7 * xi + 0.2 * (xi * (1 - xi)) for xi in x]
    left, right = 1.5, 0.8
    mono_in, mono_conv, mono_res = nonlinear_step_solve(h_old_full[1:-1], left, right, dt, dx)
    mono = [left] + mono_in + [right]
    g = h_old_full[ib]  # initial interface guess
    errs = []
    all_conv = mono_conv
    max_res = mono_res
    for _ in range(25):
        u1_in, c1, r1 = nonlinear_step_solve(h_old_full[1:ib], left, g, dt, dx)
        u1 = [left] + u1_in + [g]
        ga = u1[ia]
        u2_in, c2, r2 = nonlinear_step_solve(h_old_full[ia + 1:N], ga, right, dt, dx)
        u2 = [ga] + u2_in + [right]
        all_conv &= c1 and c2
        max_res = max(max_res, r1, r2)
        g = u2[ib - ia]
        errs.append(abs(g - mono[ib]))
    rates = [errs[k + 1] / errs[k] for k in range(3) if errs[k] > 0]
    r_lin = float(rho(Fr(ia, N), Fr(ib, N)))
    ok = all_conv and max_res < 1e-12 and errs[-1] < 1e-12 and all(rr < 1 for rr in rates)
    record("probe_sc_nonlinear_diffusive_wave_rate", ok,
           "IEEE-754 float, K(h)=h^(5/3), implicit step dt=0.05: Picard converged=%s max_res=%.2e; "
           "observed sweep rates %s vs linear-Laplace rho=%.4f; final interface error %.2e "
           "(nonlinear/transient rate is NOT covered by the L1 theorem; float magnitude probe only)"
           % (all_conv, max_res, ", ".join("%.3e" % rr for rr in rates), r_lin, errs[-1]))


def coupled_profile(N, hU, hT):
    return laplace_dirichlet(hU, hT, N - 1)


def probe_c5_flow_reversal_backwater_counterexample():
    # (a) C5.4 exact numbers.
    K, hU, hT0, hT, xg = Fr(1), Fr(1), Fr(0), Fr(2), Fr(1, 2)
    coupled = hU + (hT - hU) * xg
    oneway = hU + (hT0 - hU) * xg
    q_true, q_design = K * (hU - hT), K * (hU - hT0)
    ok_a = coupled == Fr(3, 2) and oneway == Fr(1, 2) and q_true == -1 and q_design == 1
    # (b) Discrete FD reach N=20, interface at node 10: one-way freezes design tailwater hT0.
    N, iG = 20, 10
    true_prof = coupled_profile(N, hU, hT)
    design_prof = coupled_profile(N, hU, hT0)
    err = abs(true_prof[iG] - design_prof[iG])
    lb = Fr(iG, N) * (hT - hU)
    exact_err = Fr(iG, N) * (hT - hT0)
    flux_true = (true_prof[iG] - true_prof[iG + 1]) * N * K
    flux_ow = (design_prof[iG] - design_prof[iG + 1]) * N * K
    ok_b = err == exact_err and err > lb > 0 and flux_true < 0 < flux_ow
    # (c) Overlapping Schwarz on the same reach recovers the coupled interface stage.
    ia, ib = 7, 13
    g = design_prof[ib]
    sweeps = 0
    while abs(g - true_prof[ib]) > Fr(1, 10 ** 12):
        u1 = laplace_dirichlet(hU, g, ib - 1)
        u2 = laplace_dirichlet(u1[ia], hT, N - ia - 1)
        g = u2[ib - ia]
        sweeps += 1
    u1 = laplace_dirichlet(hU, g, ib - 1)
    schw_err = abs(u1[iG] - true_prof[iG])
    ok_c = schw_err < lb and sweeps < 60
    # (d) The backwater coupling is active here (subcritical / reversed): OW.10.
    ok_d = Fr(1) * max(Fr(0), Fr(1) - Fr(-1, 2)) > 0
    record("probe_c5_flow_reversal_backwater_counterexample", ok_a and ok_b and ok_c and ok_d,
           "C5.4: coupled stage=%s, one-way stage=%s, flux true=%s vs design=+%s; FD reach N=20: "
           "one-way interface error=%s (= xG*(hT-hT0)) > lower bound %s, interface flux %s (true) vs "
           "+%s (one-way); overlapping Schwarz [7/20,13/20] reaches |err|=%.2e < bound in %d sweeps"
           % (coupled, oneway, q_true, q_design, err, lb, flux_true, flux_ow,
              float(schw_err), sweeps))


def main() -> int:
    print("domains/subdomain_interface: standalone L1 model-level probes "
          "(NOT compiled-engine L2)")
    for probe in (
        probe_if_skew_conservation_exact,
        probe_if_nonskew_interface_mass_creation,
        probe_if_async_dt_interface_defect,
        probe_if_dry_clamp_mass_defect,
        probe_ow_mmatrix_comparison_exact,
        probe_ow_perturbation_magnitude_bound,
        probe_ow_nonmonotone_operator_falsifier,
        probe_ow_froude_threshold_sweep,
        probe_sc_discrete_schwarz_rate_exact,
        probe_sc_overlap_width_sweep,
        probe_sc_nonlinear_diffusive_wave_rate,
        probe_c5_flow_reversal_backwater_counterexample,
    ):
        probe()
    failed = [n for n, ok, _ in RESULTS if not ok]
    print("SUMMARY: %d/%d probes PASS%s" % (len(RESULTS) - len(failed), len(RESULTS),
                                           "" if not failed else " (FAILED: %s)" % ", ".join(failed)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
