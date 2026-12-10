#!/usr/bin/env python3
"""Executable L2 magnitude, float-rounding, and boundary probes paired with
`domains/faer_direct_accel` (FloodLean v2.2).

Run with zero bytecode pollution:
    PYTHONDONTWRITEBYTECODE=1 python -I -B domains/faer_direct_accel/probes/verify_faer_accel_l2.py

Every probe function name matches the Paired L2 boundary probe column of the
Abstraction & Placeholder Ledgers in:
  - FloodLeanFaerDirectAccel/Spec/SymmetricEquilibration.lean
  - FloodLeanFaerDirectAccel/Spec/ChordNewtonRootEquivalence.lean
  - FloodLeanFaerDirectAccel/Spec/SubtreeDisjointCommutativity.lean

Author: William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation
        (ORCID: 0009-0009-3288-8204)
License: MIT
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction
from typing import Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Helpers: dense Cholesky (f32 / f64), triangular solve, and PCG
# ---------------------------------------------------------------------------

def cholesky_lower_f32(mat_f32: np.ndarray) -> Tuple[bool, np.ndarray]:
    """Attempt dense Cholesky factorization in IEEE-754 float32.
    Returns (ok, L_f32). Fails cleanly if any pivot <= 0 or non-finite."""
    n = mat_f32.shape[0]
    L = np.zeros((n, n), dtype=np.float32)
    for j in range(n):
        s = np.float32(0.0)
        for k in range(j):
            s = np.float32(s + np.float32(L[j, k] * L[j, k]))
        diag = np.float32(mat_f32[j, j] - s)
        if not np.isfinite(diag) or diag <= np.float32(0.0):
            return False, L
        ljj = np.float32(np.sqrt(diag))
        if not np.isfinite(ljj) or ljj == np.float32(0.0):
            return False, L
        L[j, j] = ljj
        for i in range(j + 1, n):
            dot = np.float32(0.0)
            for k in range(j):
                dot = np.float32(dot + np.float32(L[i, k] * L[j, k]))
            val = np.float32(np.float32(mat_f32[i, j] - dot) / ljj)
            if not np.isfinite(val):
                return False, L
            L[i, j] = val
    return True, L


def solve_cholesky_apply_f64(L: np.ndarray, rhs: np.ndarray) -> np.ndarray:
    """Apply (L L^T)^{-1} rhs in float64 (works for both f32-cast and f64 factors)."""
    Lf = L.astype(np.float64, copy=False)
    n = Lf.shape[0]
    y = np.zeros(n, dtype=np.float64)
    for i in range(n):
        y[i] = (rhs[i] - float(np.dot(Lf[i, :i], y[:i]))) / Lf[i, i]
    x = np.zeros(n, dtype=np.float64)
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - float(np.dot(Lf[i + 1:, i], x[i + 1:]))) / Lf[i, i]
    return x


def pcg_f64(
    A: np.ndarray,
    b: np.ndarray,
    apply_precond,
    tol: float = 1e-12,
    max_iter: int = 60,
) -> Tuple[np.ndarray, int, float]:
    """Float64 Preconditioned Conjugate Gradient with true residual check."""
    n = A.shape[0]
    x = np.zeros(n, dtype=np.float64)
    r = b.copy()
    bnorm = float(np.linalg.norm(b, ord=np.inf))
    if bnorm == 0.0:
        return x, 0, 0.0
    z = apply_precond(r)
    p = z.copy()
    rz = float(np.dot(r, z))
    for k in range(1, max_iter + 1):
        Ap = A @ p
        pAp = float(np.dot(p, Ap))
        if not math.isfinite(pAp) or pAp <= 0.0:
            break
        alpha = rz / pAp
        x = x + alpha * p
        r = b - A @ x  # true f64 residual prevents drift
        rel = float(np.linalg.norm(r, ord=np.inf)) / bnorm
        if rel <= tol:
            return x, k, rel
        z = apply_precond(r)
        rz_new = float(np.dot(r, z))
        if not math.isfinite(rz_new) or rz == 0.0:
            break
        beta = rz_new / rz
        p = z + beta * p
        rz = rz_new
    rel = float(np.linalg.norm(b - A @ x, ord=np.inf)) / bnorm
    return x, max_iter, rel


def make_diagonally_scaled_m_matrix(n: int, diag_span: float, eps_shift: float) -> np.ndarray:
    """Build an n x n symmetric SPD M-matrix whose raw diagonal spans [1, diag_span]
    and whose post-equilibration condition number is controlled by eps_shift."""
    # Start with unit-diagonal SPD M-matrix (1D Poisson + diagonal shift)
    A_hat = np.zeros((n, n), dtype=np.float64)
    c = 0.5 / (1.0 + eps_shift)
    for i in range(n):
        A_hat[i, i] = 1.0
        if i > 0:
            A_hat[i, i - 1] = -c
            A_hat[i - 1, i] = -c
    # Apply positive diagonal congruence D A_hat D to create heterogeneous diagonal scales
    exps = np.linspace(0.0, math.log10(diag_span), n)
    d = np.power(10.0, 0.5 * exps)
    A = (d[:, None] * A_hat) * d[None, :]
    return A


def eq_f32_llt_pcg_solve(
    A: np.ndarray,
    b: np.ndarray,
    tol: float = 1e-12,
    pcg_budget: int = 25,
) -> Dict[str, object]:
    """Reference implementation of Eq-F32-LLT-PCG with automatic f64 Cholesky fallback."""
    diag = np.diag(A)
    s = 1.0 / np.sqrt(diag)
    A_hat = (s[:, None] * A) * s[None, :]
    b_hat = s * b

    # Attempt f32 Cholesky on equilibrated matrix
    ok_f32, L_f32 = cholesky_lower_f32(A_hat.astype(np.float32))
    fallback_triggered = False
    fallback_reason = "none"

    if ok_f32:
        y, iters, rel_hat = pcg_f64(
            A_hat,
            b_hat,
            lambda r: solve_cholesky_apply_f64(L_f32, r),
            tol=tol,
            max_iter=pcg_budget,
        )
        x = s * y
        rel_orig = float(np.linalg.norm(b - A @ x, ord=np.inf)) / float(np.linalg.norm(b, ord=np.inf))
        if rel_orig <= max(tol * 100.0, 1e-10) and rel_hat <= tol:
            return {
                "x": x,
                "used_f64_fallback": False,
                "fallback_reason": "none",
                "pcg_iters": iters,
                "rel_res_orig": rel_orig,
                "rel_res_hat": rel_hat,
            }
        fallback_triggered = True
        fallback_reason = f"f32_pcg_stall(iters={iters},rel_hat={rel_hat:.2e})"
    else:
        fallback_triggered = True
        fallback_reason = "f32_nonpositive_pivot"

    # Automatic f64 Cholesky fallback on equilibrated system + 1 iterative refinement step
    L_f64 = np.linalg.cholesky(A_hat)
    y = solve_cholesky_apply_f64(L_f64, b_hat)
    r_hat = b_hat - A_hat @ y
    y = y + solve_cholesky_apply_f64(L_f64, r_hat)
    x = s * y
    rel_orig = float(np.linalg.norm(b - A @ x, ord=np.inf)) / float(np.linalg.norm(b, ord=np.inf))
    rel_hat = float(np.linalg.norm(b_hat - A_hat @ y, ord=np.inf)) / float(np.linalg.norm(b_hat, ord=np.inf))
    return {
        "x": x,
        "used_f64_fallback": fallback_triggered,
        "fallback_reason": fallback_reason,
        "pcg_iters": 1,
        "rel_res_orig": rel_orig,
        "rel_res_hat": rel_hat,
    }


# ---------------------------------------------------------------------------
# Module 1 Probes: SymmetricEquilibration
# ---------------------------------------------------------------------------

def probe_equilibration_condition_sweep() -> Dict[str, object]:
    """Exact rational verification of the 2x2 Lean witness plus diagonal-scale sweep."""
    # 1. Exact rational witness verification matching Witness/SymmetricEquilibration.lean
    A_rat = [[Fraction(4), Fraction(-1)], [Fraction(-1), Fraction(9)]]
    s_rat = [Fraction(1, 2), Fraction(1, 3)]
    A_hat_rat = [[s_rat[i] * A_rat[i][j] * s_rat[j] for j in range(2)] for i in range(2)]
    assert A_hat_rat[0][0] == 1 and A_hat_rat[1][1] == 1
    assert A_hat_rat[0][1] == A_hat_rat[1][0] == Fraction(-1, 6) <= 0
    x_rat = [Fraction(3, 5), Fraction(-7, 11)]
    b_rat = [sum(A_rat[i][j] * x_rat[j] for j in range(2)) for i in range(2)]
    y_rat = [x_rat[i] / s_rat[i] for i in range(2)]
    b_hat_rat = [sum(A_hat_rat[i][j] * y_rat[j] for j in range(2)) for i in range(2)]
    assert b_hat_rat == [s_rat[i] * b_rat[i] for i in range(2)]
    q_orig = sum(x_rat[i] * A_rat[i][j] * x_rat[j] for i in range(2) for j in range(2))
    q_hat = sum(y_rat[i] * A_hat_rat[i][j] * y_rat[j] for i in range(2) for j in range(2))
    assert q_orig == q_hat and q_orig > 0

    # 2. Severe diagonal scale heterogeneity: raw kappa up to 1e12, equilibrated kappa ~ 20
    n = 16
    results = []
    for diag_span in [1e2, 1e4, 1e6, 1e8, 1e10, 1e12]:
        A = make_diagonally_scaled_m_matrix(n, diag_span=diag_span, eps_shift=0.05)
        x_true = np.linspace(1.0, 2.0, n)
        b = A @ x_true
        kappa_raw = float(np.linalg.cond(A))
        s = 1.0 / np.sqrt(np.diag(A))
        A_hat = (s[:, None] * A) * s[None, :]
        kappa_hat = float(np.linalg.cond(A_hat))
        out = eq_f32_llt_pcg_solve(A, b, tol=1e-12)
        assert not out["used_f64_fallback"], f"Expected f32 PCG success when kappa(A_hat)={kappa_hat:.1f}"
        assert out["rel_res_orig"] <= 1e-11, f"Residual too large: {out['rel_res_orig']}"
        results.append({
            "diag_span": diag_span,
            "kappa_raw": round(kappa_raw, 2),
            "kappa_hat": round(kappa_hat, 2),
            "pcg_iters": out["pcg_iters"],
            "rel_res_orig": out["rel_res_orig"],
            "fallback": out["used_f64_fallback"],
        })
    return {"status": "PASS", "exact_rational_witness": "OK", "diag_span_sweep": results}


def probe_equilibration_sqrt_rounding_and_diag() -> Dict[str, object]:
    """Quantify IEEE-754 f64 and f32 unit-diagonal rounding defect |s_i^2 * A_ii - 1|."""
    diags = np.logspace(-12, 12, 25, dtype=np.float64)
    s64 = 1.0 / np.sqrt(diags)
    err64 = np.max(np.abs(s64 * diags * s64 - 1.0))

    diags32 = diags.astype(np.float32)
    s32 = np.float32(1.0) / np.sqrt(diags32)
    err32 = float(np.max(np.abs(s32 * diags32 * s32 - np.float32(1.0))))

    assert err64 <= 1e-15, f"f64 unit-diagonal rounding exceeded 1e-15: {err64}"
    assert err32 <= 1e-6, f"f32 unit-diagonal rounding exceeded 1e-6: {err32}"
    return {
        "status": "PASS",
        "max_unit_diag_err_f64": float(err64),
        "max_unit_diag_err_f32": err32,
    }


def probe_equilibration_f32_cliff_and_f64_fallback() -> Dict[str, object]:
    """Sweep post-equilibration condition number kappa(A_hat) from ~1e2 to ~1e12,
    verifying f32 PCG convergence below the cliff and automatic f64 fallback above it."""
    n = 16
    # For 1D tridiagonal with off-diag -0.5/(1+eps), lambda_min ~ eps + pi^2/(2*(n+1)^2)
    # To reach kappa(A_hat) up to 1e12 on small n, use a 2-block SPD M-matrix with controlled
    # coupling 1 - delta between adjacent cells: [[1, -(1-delta)], [-(1-delta), 1]] has
    # eigenvalues (delta, 2 - delta), so kappa(A_hat) = (2 - delta) / delta!
    sweep_targets = [1e2, 1e4, 1e6, 1e8, 1e10, 1e12]
    rows = []
    f32_succeeded_low = False
    f64_fallback_fired_high = False

    for target_kappa in sweep_targets:
        delta = 2.0 / (target_kappa + 1.0)
        c = 1.0 - delta
        # Build 4x4 block-diagonal SPD M-matrix with heterogeneous raw diagonals (1e-2..1e6)
        A_hat = np.array([
            [1.0, -c, 0.0, 0.0],
            [-c, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, -0.25],
            [0.0, 0.0, -0.25, 1.0],
        ], dtype=np.float64)
        d = np.array([1e-1, 1e2, 1e0, 1e3], dtype=np.float64)
        A = (d[:, None] * A_hat) * d[None, :]
        x_true = np.array([1.5, -0.75, 2.25, 0.5], dtype=np.float64)
        b = A @ x_true
        kappa_hat = float(np.linalg.cond(A_hat))

        out = eq_f32_llt_pcg_solve(A, b, tol=1e-12, pcg_budget=25)
        if target_kappa <= 1e4:
            assert not out["used_f64_fallback"], f"Unexpected fallback at kappa_hat={kappa_hat:.2e}"
            assert out["rel_res_orig"] <= 1e-11
            f32_succeeded_low = True
        if target_kappa >= 1e8:
            assert out["used_f64_fallback"], f"Expected f64 fallback cliff at kappa_hat={kappa_hat:.2e}"
            f64_fallback_fired_high = True
        # Even at kappa=1e12, f64 fallback recovers accurate f64 residual
        assert out["rel_res_orig"] <= 1e-10, f"Fallback residual too large at kappa={kappa_hat:.2e}: {out['rel_res_orig']}"
        rows.append({
            "target_kappa_hat": target_kappa,
            "actual_kappa_hat": float(f"{kappa_hat:.3e}"),
            "used_f64_fallback": out["used_f64_fallback"],
            "fallback_reason": out["fallback_reason"],
            "pcg_iters": out["pcg_iters"],
            "rel_res_orig": float(f"{out['rel_res_orig']:.3e}"),
        })

    assert f32_succeeded_low and f64_fallback_fired_high
    return {"status": "PASS", "kappa_hat_cliff_sweep": rows}


def probe_equilibration_near_zero_diagonal_guard() -> Dict[str, object]:
    """Verify dry-cell zero/near-zero diagonal boundary requires a floor clamp."""
    diag_floor = 1e-12
    raw_diags = np.array([0.0, 1e-300, 1e-15, 1e-6, 10.0], dtype=np.float64)
    # Unguarded scaling fails (inf or huge > 1e150) at dry/underflow diagonals
    with np.errstate(divide="ignore"):
        unguarded_s = 1.0 / np.sqrt(raw_diags)
    assert not np.all(np.isfinite(unguarded_s)), "Expected inf on zero diagonal without guard"

    # Guarded floor clamp keeps scaling finite and bounded by 1 / sqrt(diag_floor)
    clamped = np.maximum(raw_diags, diag_floor)
    guarded_s = 1.0 / np.sqrt(clamped)
    assert np.all(np.isfinite(guarded_s)) and np.all(guarded_s > 0.0)
    assert float(np.max(guarded_s)) <= 1.0 / math.sqrt(diag_floor) + 1e-9
    return {
        "status": "PASS",
        "unguarded_zero_diag": str(unguarded_s[0]),
        "guarded_max_scale": float(np.max(guarded_s)),
        "diag_floor": diag_floor,
    }


# ---------------------------------------------------------------------------
# Module 2 Probes: ChordNewtonRootEquivalence
# ---------------------------------------------------------------------------

def nonlinear_sw_residual_and_jac(
    z: np.ndarray,
    z_prev: np.ndarray,
    T: np.ndarray,
    q: np.ndarray,
    alpha_nl: float = 0.3,
) -> Tuple[np.ndarray, np.ndarray]:
    """Smooth monotone 2D shallow-water cell mass-balance residual:
       F(z) = V(z) - V(z_prev) + T @ z - q
    with strictly increasing storage V_i(h) = h + alpha_nl * (h^2 / (1 + h^2)) * h."""
    def V(h: np.ndarray) -> np.ndarray:
        return h + alpha_nl * (h ** 3) / (1.0 + h ** 2)

    def dV(h: np.ndarray) -> np.ndarray:
        # d/dh [h^3 / (1 + h^2)] = (3 h^2 (1 + h^2) - h^3 (2 h)) / (1 + h^2)^2 = (3 h^2 + h^4) / (1 + h^2)^2
        return 1.0 + alpha_nl * (3.0 * h ** 2 + h ** 4) / ((1.0 + h ** 2) ** 2)

    F = (V(z) - V(z_prev)) + T @ z - q
    J = np.diag(dV(z)) + T
    return F, J


def probe_chord_newton_residual_gate_invariance() -> Dict[str, object]:
    """Verify fresh Newton vs stale Chord-Newton (factor cached at iter 0) both satisfy
    identical per-cell and global conservation bounds once passing |F(z)|_inf <= eps."""
    n = 12
    T = np.zeros((n, n), dtype=np.float64)
    for i in range(n):
        T[i, i] = 0.4
        if i > 0:
            T[i, i - 1] = -0.2
            T[i - 1, i] = -0.2
    z_prev = np.linspace(0.5, 1.2, n)
    q = np.linspace(0.1, 0.35, n)
    eps = 1e-12

    # 1. Fresh exact Newton
    z_fresh = z_prev.copy()
    fresh_iters = 0
    for k in range(1, 30):
        F, J = nonlinear_sw_residual_and_jac(z_fresh, z_prev, T, q)
        if float(np.linalg.norm(F, ord=np.inf)) <= eps:
            fresh_iters = k - 1
            break
        dz = np.linalg.solve(J, -F)
        z_fresh = z_fresh + dz
        fresh_iters = k

    # 2. Stale Chord-Newton (single Cholesky factorization at iter 0)
    z_chord = z_prev.copy()
    _, J0 = nonlinear_sw_residual_and_jac(z_chord, z_prev, T, q)
    L0 = np.linalg.cholesky(J0)
    chord_iters = 0
    for k in range(1, 60):
        F, _ = nonlinear_sw_residual_and_jac(z_chord, z_prev, T, q)
        if float(np.linalg.norm(F, ord=np.inf)) <= eps:
            chord_iters = k - 1
            break
        dz = solve_cholesky_apply_f64(L0, -F)
        z_chord = z_chord + dz
        chord_iters = k

    F_fresh, _ = nonlinear_sw_residual_and_jac(z_fresh, z_prev, T, q)
    F_chord, _ = nonlinear_sw_residual_and_jac(z_chord, z_prev, T, q)
    inf_fresh = float(np.linalg.norm(F_fresh, ord=np.inf))
    inf_chord = float(np.linalg.norm(F_chord, ord=np.inf))
    glob_fresh = abs(float(np.sum(F_fresh)))
    glob_chord = abs(float(np.sum(F_chord)))
    root_diff = float(np.linalg.norm(z_fresh - z_chord, ord=np.inf))

    assert inf_fresh <= eps and inf_chord <= eps
    assert glob_fresh <= n * eps and glob_chord <= n * eps
    assert root_diff <= 1e-11, f"Fresh vs Chord root diverged: {root_diff}"
    return {
        "status": "PASS",
        "eps": eps,
        "fresh_iters": fresh_iters,
        "chord_iters": chord_iters,
        "inf_res_fresh": float(f"{inf_fresh:.3e}"),
        "inf_res_chord": float(f"{inf_chord:.3e}"),
        "global_mass_defect_chord": float(f"{glob_chord:.3e}"),
        "global_bound_n_eps": n * eps,
        "root_diff_inf": float(f"{root_diff:.3e}"),
    }


def probe_chord_newton_wetting_front_jump_c8() -> Dict[str, object]:
    """Compare monotone contraction (rho < 1) against Control C8 wetting-front diagonal
    jump (||I - M^{-1} J||_inf >> 1) where stale chord diverges until refactorization."""
    # Part A: Linear contraction regime matching CN.3-CN.6 (M^{-1} = diag(0.5), J = diag(1.5, 2.5))
    M_inv = np.diag([0.5, 0.5])
    J_mild = np.diag([1.5, 2.5])
    E_mild = np.eye(2) - M_inv @ J_mild
    rho = float(np.linalg.norm(E_mild, ord=np.inf))
    assert abs(rho - 0.25) < 1e-15
    e = np.array([1.0, -0.8], dtype=np.float64)
    B = float(np.linalg.norm(e, ord=np.inf))
    for k in range(1, 10):
        e = E_mild @ e
        assert float(np.linalg.norm(e, ord=np.inf)) <= (rho ** k) * B + 1e-15

    # Part B: Control C8 wetting-front jump (dry cell floods: storage area jumps 1e-2 -> 10.0)
    T = np.array([[0.2, -0.1], [-0.1, 0.2]], dtype=np.float64)
    J_dry = np.diag([1e-2, 1.0]) + T
    J_wet = np.diag([10.0, 1.0]) + T
    M0_inv = np.linalg.inv(J_dry)
    E_jump = np.eye(2) - M0_inv @ J_wet
    rho_jump = float(np.linalg.norm(E_jump, ord=np.inf))
    assert rho_jump > 10.0, f"Expected wetting-front jump spectral blow-up, got {rho_jump}"

    # Verify stale chord diverges immediately on C8 jump
    e_stale = np.array([1.0, 0.0], dtype=np.float64)
    e_stale_next = E_jump @ e_stale
    assert float(np.linalg.norm(e_stale_next, ord=np.inf)) > 10.0 * float(np.linalg.norm(e_stale, ord=np.inf))

    # Verify adaptive refactorization trigger (||e_next|| > 0.8 ||e|| -> refactor J_wet) restores exact solve
    triggered = float(np.linalg.norm(e_stale_next, ord=np.inf)) > 0.8 * float(np.linalg.norm(e_stale, ord=np.inf))
    assert triggered
    E_refactored = np.eye(2) - np.linalg.inv(J_wet) @ J_wet
    e_recovered = E_refactored @ e_stale
    assert float(np.linalg.norm(e_recovered, ord=np.inf)) <= 1e-15

    return {
        "status": "PASS",
        "contraction_rho": rho,
        "c8_wetting_jump_rho": round(rho_jump, 2),
        "stale_chord_diverged": True,
        "adaptive_refactor_restored_err": float(np.linalg.norm(e_recovered, ord=np.inf)),
    }


def probe_chord_newton_pass0_exit_bypass_falsifier() -> Dict[str, object]:
    """Falsifier for dw.rs:929 unconditional initial-solve exit bypass: exiting after
    one linear solve without checking |F(z_1)|_inf <= eps leaves a large mass defect."""
    n = 4
    T = np.diag([0.4] * n) - 0.1 * (np.eye(n, k=1) + np.eye(n, k=-1))
    z_prev = np.array([0.05, 0.05, 0.05, 0.05], dtype=np.float64)
    q = np.array([2.0, 0.5, 0.5, 0.5], dtype=np.float64)
    eps = 1e-10

    # Pass 0 single Newton step with strong nonlinearity (alpha_nl = 5.0)
    F0, J0 = nonlinear_sw_residual_and_jac(z_prev, z_prev, T, q, alpha_nl=5.0)
    z1 = z_prev + np.linalg.solve(J0, -F0)
    F1, _ = nonlinear_sw_residual_and_jac(z1, z_prev, T, q, alpha_nl=5.0)
    pass0_defect = float(np.linalg.norm(F1, ord=np.inf))
    assert pass0_defect > 1e-1, f"Expected large pass-0 residual defect, got {pass0_defect}"

    # Continuing with residual gate converges cleanly below eps
    z = z1.copy()
    iters = 1
    for _ in range(20):
        Fk, Jk = nonlinear_sw_residual_and_jac(z, z_prev, T, q, alpha_nl=5.0)
        if float(np.linalg.norm(Fk, ord=np.inf)) <= eps:
            break
        z = z + np.linalg.solve(Jk, -Fk)
        iters += 1
    F_final, _ = nonlinear_sw_residual_and_jac(z, z_prev, T, q, alpha_nl=5.0)
    final_defect = float(np.linalg.norm(F_final, ord=np.inf))
    assert final_defect <= eps
    return {
        "status": "PASS",
        "pass0_unverified_defect_inf": float(f"{pass0_defect:.3e}"),
        "gated_final_defect_inf": float(f"{final_defect:.3e}"),
        "gated_iters": iters,
    }


# ---------------------------------------------------------------------------
# Module 3 Probes: SubtreeDisjointCommutativity
# ---------------------------------------------------------------------------

def build_etree_spd_matrix() -> Tuple[np.ndarray, Dict[int, List[int]]]:
    """Construct a 15-column sparse SPD matrix whose elimination tree is a complete
    4-level binary tree (leaves 0..7 -> internal 8..11 -> internal 12..13 -> root 14)."""
    n = 15
    # Parent map of a complete binary tree in post-order / level order (children < parent)
    children: Dict[int, List[int]] = {
        0: [], 1: [], 2: [], 3: [], 4: [], 5: [], 6: [], 7: [],
        8: [0, 1], 9: [2, 3], 10: [4, 5], 11: [6, 7],
        12: [8, 9], 13: [10, 11],
        14: [12, 13],
    }
    # Build SPD matrix with nonzeros strictly along tree ancestor edges (so no cross-subtree fill!)
    rng = np.random.default_rng(20261210)
    A = np.zeros((n, n), dtype=np.float64)
    # Connect each node to its parent and grandparent along the tree
    parent = {}
    for p, chs in children.items():
        for c in chs:
            parent[c] = p
    for node in range(n):
        anc = parent.get(node)
        while anc is not None:
            w = -float(rng.uniform(0.05, 0.25))
            A[node, anc] = w
            A[anc, node] = w
            anc = parent.get(anc)
    for i in range(n):
        A[i, i] = float(np.sum(np.abs(A[i, :]))) + 1.5
    return A, children


def left_looking_column_update(A: np.ndarray, L: np.ndarray, j: int, desc_cols: List[int]) -> None:
    """Pure sequential left-looking Cholesky update for column j reading only
    already-factored descendant columns in canonical ascending index order."""
    n = A.shape[0]
    col = A[j:, j].copy()
    for k in sorted(desc_cols):
        lkj = L[j, k]
        if lkj != 0.0:
            col -= L[j:, k] * lkj
    diag = math.sqrt(col[0])
    L[j, j] = diag
    L[j + 1:, j] = col[1:] / diag


def all_descendants(children: Dict[int, List[int]], node: int) -> List[int]:
    out: List[int] = []
    stack = list(children[node])
    while stack:
        c = stack.pop()
        out.append(c)
        stack.extend(children[c])
    return sorted(out)


def random_topological_order(children: Dict[int, List[int]], rng: random.Random) -> List[int]:
    """Generate a random valid topological schedule (every child before its parent),
    simulating arbitrary multi-thread completion orders across disjoint sibling subtrees."""
    remaining = {node: set(chs) for node, chs in children.items()}
    order: List[int] = []
    while remaining:
        ready = sorted(node for node, deps in remaining.items() if not deps)
        choice = rng.choice(ready)
        order.append(choice)
        del remaining[choice]
        for deps in remaining.values():
            deps.discard(choice)
    return order


def probe_subtree_etree_schedule_bit_determinism() -> Dict[str, object]:
    """Run 50 random topological schedules on a 15-column binary elimination tree
    and verify 0-ULP bit-for-bit identical IEEE-754 float64 Cholesky factors."""
    A, children = build_etree_spd_matrix()
    n = A.shape[0]
    desc = {j: all_descendants(children, j) for j in range(n)}

    # Reference schedule: canonical 0..14 order
    L_ref = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        left_looking_column_update(A, L_ref, j, desc[j])
    ref_err = float(np.linalg.norm(L_ref @ L_ref.T - A, ord=np.inf))
    assert ref_err <= 1e-13, f"Reference Cholesky inaccurate: {ref_err}"
    ref_bits = L_ref.view(np.uint64)

    rng = random.Random(20261210)
    distinct_schedules = set()
    max_ulp_diff = 0
    for _ in range(50):
        sched = random_topological_order(children, rng)
        distinct_schedules.add(tuple(sched))
        L = np.zeros((n, n), dtype=np.float64)
        for j in sched:
            left_looking_column_update(A, L, j, desc[j])
        bits = L.view(np.uint64)
        ulp_diff = int(np.max(np.abs(bits.astype(np.int64) - ref_bits.astype(np.int64))))
        max_ulp_diff = max(max_ulp_diff, ulp_diff)
        assert np.array_equal(bits, ref_bits), f"Bit mismatch on schedule {sched}: ulp={ulp_diff}"

    assert len(distinct_schedules) >= 40, "Expected diverse random topological schedules"
    return {
        "status": "PASS",
        "schedules_tested": 50,
        "distinct_schedules": len(distinct_schedules),
        "max_ulp_diff": max_ulp_diff,
        "factor_residual_inf": float(f"{ref_err:.3e}"),
    }


def probe_subtree_nonassociative_inner_reduction_boundary() -> Dict[str, object]:
    """Demonstrate the Placeholder Ledger boundary: parallel/reordered floating-point
    summation inside a single supernode kernel is NOT bit-identical."""
    terms = [1e16, 1.0, -1e16, 1.0]
    s_order_a = ((terms[0] + terms[1]) + terms[2]) + terms[3]  # 1.0
    s_order_b = (terms[0] + terms[2]) + (terms[1] + terms[3])  # 2.0
    assert s_order_a != s_order_b
    return {
        "status": "PASS",
        "order_a_sum": s_order_a,
        "order_b_sum": s_order_b,
        "ulp_boundary_confirmed": True,
    }


def probe_subtree_ancestor_dependency_ordering_falsifier() -> Dict[str, object]:
    """Falsifier for ancestor dependency barrier: running parent 8 before child 0
    (violating W_0 cap R_8 != empty) corrupts the Cholesky factor."""
    A, children = build_etree_spd_matrix()
    n = A.shape[0]
    desc = {j: all_descendants(children, j) for j in range(n)}

    # Invalid schedule: swap parent 8 ahead of its child 0
    bad_sched = [8, 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]
    L_bad = np.zeros((n, n), dtype=np.float64)
    for j in bad_sched:
        left_looking_column_update(A, L_bad, j, desc[j])
    bad_err = float(np.linalg.norm(L_bad @ L_bad.T - A, ord=np.inf))
    assert bad_err > 1e-3, f"Expected dependency violation to corrupt factor, got {bad_err}"
    return {
        "status": "PASS",
        "violated_edge": "child=0 -> parent=8",
        "corrupted_factor_residual_inf": float(f"{bad_err:.3e}"),
    }


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------

ALL_PROBES = [
    ("probe_equilibration_condition_sweep", probe_equilibration_condition_sweep),
    ("probe_equilibration_sqrt_rounding_and_diag", probe_equilibration_sqrt_rounding_and_diag),
    ("probe_equilibration_f32_cliff_and_f64_fallback", probe_equilibration_f32_cliff_and_f64_fallback),
    ("probe_equilibration_near_zero_diagonal_guard", probe_equilibration_near_zero_diagonal_guard),
    ("probe_chord_newton_residual_gate_invariance", probe_chord_newton_residual_gate_invariance),
    ("probe_chord_newton_wetting_front_jump_c8", probe_chord_newton_wetting_front_jump_c8),
    ("probe_chord_newton_pass0_exit_bypass_falsifier", probe_chord_newton_pass0_exit_bypass_falsifier),
    ("probe_subtree_etree_schedule_bit_determinism", probe_subtree_etree_schedule_bit_determinism),
    ("probe_subtree_nonassociative_inner_reduction_boundary", probe_subtree_nonassociative_inner_reduction_boundary),
    ("probe_subtree_ancestor_dependency_ordering_falsifier", probe_subtree_ancestor_dependency_ordering_falsifier),
]


def main() -> int:
    summary = {}
    for name, fn in ALL_PROBES:
        res = fn()
        summary[name] = res
        print(f"[PASS] {name}")
    print("\n--- L2 Probe Summary (JSON) ---")
    print(json.dumps(summary, indent=2))
    print(f"\nALL {len(ALL_PROBES)} L2 PROBES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
