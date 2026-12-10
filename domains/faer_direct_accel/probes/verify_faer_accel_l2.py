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

import concurrent.futures
import json
import math
import random
import sys
import time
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
    A_hat = np.zeros((n, n), dtype=np.float64)
    c = 0.5 / (1.0 + eps_shift)
    for i in range(n):
        A_hat[i, i] = 1.0
        if i > 0:
            A_hat[i, i - 1] = -c
            A_hat[i - 1, i] = -c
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
    """Exact rational verification of the 2x2 Lean witness plus diagonal-scale sweep
    (measuring scaling round-off stability across diag_span = 1e2..1e12 at fixed kappa_hat = 30.33)."""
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

    # 2. Severe diagonal scale heterogeneity: raw kappa up to ~1.77e12, invariant kappa_hat = 30.33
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
        fwd_err = float(np.linalg.norm(out["x"] - x_true, ord=np.inf) / np.linalg.norm(x_true, ord=np.inf))
        assert not out["used_f64_fallback"], f"Expected f32 PCG success when kappa(A_hat)={kappa_hat:.1f}"
        assert out["rel_res_orig"] <= 1e-11, f"Residual too large: {out['rel_res_orig']}"
        assert out["rel_res_hat"] <= 1e-12, f"Equilibrated residual too large: {out['rel_res_hat']}"
        assert fwd_err <= 1e-9, f"Forward error too large at kappa_hat=30.33: {fwd_err}"
        results.append({
            "diag_span": diag_span,
            "kappa_raw": round(kappa_raw, 2),
            "kappa_hat": round(kappa_hat, 2),
            "pcg_iters": out["pcg_iters"],
            "rel_res_orig": float(f"{out['rel_res_orig']:.3e}"),
            "rel_res_hat": float(f"{out['rel_res_hat']:.3e}"),
            "forward_err_inf": float(f"{fwd_err:.3e}"),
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
    """Exercise BOTH f32->f64 fallback triggers:
      1. `f32_nonpositive_pivot` across kappa(A_hat) = 1e2..1e12 (including 1e7, cliff at >= 1e8),
         reporting BOTH relative residuals (orig & equilibrated) AND forward error ||x - x_true||/||x_true||.
      2. Genuine `f32_pcg_stall` on a 64x64 bimodal SPD system (kappa(A_hat) ~ 4.93e7) where all
         f32 pivots remain strictly positive (ok_f32 = True) yet f32 rounding stalls PCG at budget=25."""
    # Part 1: Controlled 2-block SPD M-matrix sweep across 1e2..1e12 (including 1e7)
    sweep_targets = [1e2, 1e4, 1e6, 1e7, 1e8, 1e10, 1e12]
    rows = []
    f32_succeeded_up_to_1e7 = True
    f32_nonpositive_pivot_seen = False

    for target_kappa in sweep_targets:
        delta = 2.0 / (target_kappa + 1.0)
        c = 1.0 - delta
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
        fwd_err = float(np.linalg.norm(out["x"] - x_true, ord=np.inf) / np.linalg.norm(x_true, ord=np.inf))

        if target_kappa <= 1e7:
            assert not out["used_f64_fallback"], f"Unexpected fallback at kappa_hat={kappa_hat:.2e}"
        else:
            assert out["used_f64_fallback"], f"Expected f64 fallback cliff at kappa_hat={kappa_hat:.2e}"
            assert out["fallback_reason"] == "f32_nonpositive_pivot"
            f32_nonpositive_pivot_seen = True

        # Assert BOTH original and equilibrated relative residuals (not just unscaled residual)
        assert out["rel_res_orig"] <= 1e-10, f"Residual too large at kappa={kappa_hat:.2e}: {out['rel_res_orig']}"
        assert out["rel_res_hat"] <= 1e-12, f"Equilibrated residual too large at kappa={kappa_hat:.2e}: {out['rel_res_hat']}"
        rows.append({
            "target_kappa_hat": target_kappa,
            "actual_kappa_hat": float(f"{kappa_hat:.3e}"),
            "used_f64_fallback": out["used_f64_fallback"],
            "fallback_reason": out["fallback_reason"],
            "pcg_iters": out["pcg_iters"],
            "rel_res_orig": float(f"{out['rel_res_orig']:.3e}"),
            "rel_res_hat": float(f"{out['rel_res_hat']:.3e}"),
            "forward_err_inf": float(f"{fwd_err:.3e}"),
        })

    # Part 2: Genuine f32_pcg_stall branch (ok_f32 == True, yet PCG hits budget=25)
    n_stall = 64
    rng = np.random.default_rng(2028)
    Q, _ = np.linalg.qr(rng.standard_normal((n_stall, n_stall)))
    eigs = np.concatenate([np.linspace(1.0, 2.0, 52), np.linspace(1.75e7, 3.5e7, 12)])
    A_stall = (Q * eigs) @ Q.T
    A_stall = 0.5 * (A_stall + A_stall.T)
    s_stall = 1.0 / np.sqrt(np.diag(A_stall))
    A_stall_hat = (s_stall[:, None] * A_stall) * s_stall[None, :]
    ok_f32_stall, _ = cholesky_lower_f32(A_stall_hat.astype(np.float32))
    assert ok_f32_stall, "Expected all f32 pivots to remain positive on the PCG-stall test matrix"
    x_stall_true = np.linspace(-1.0, 2.0, n_stall)
    b_stall = A_stall @ x_stall_true
    out_stall = eq_f32_llt_pcg_solve(A_stall, b_stall, tol=1e-12, pcg_budget=25)
    fwd_err_stall = float(
        np.linalg.norm(out_stall["x"] - x_stall_true, ord=np.inf)
        / np.linalg.norm(x_stall_true, ord=np.inf)
    )
    assert out_stall["used_f64_fallback"], "Expected f32_pcg_stall fallback to fire"
    assert str(out_stall["fallback_reason"]).startswith("f32_pcg_stall("), (
        f"Expected f32_pcg_stall branch, got {out_stall['fallback_reason']}"
    )
    assert out_stall["rel_res_orig"] <= 1e-14
    assert out_stall["rel_res_hat"] <= 1e-14
    assert fwd_err_stall <= 1e-7

    stall_summary = {
        "n": n_stall,
        "actual_kappa_hat": float(f"{float(np.linalg.cond(A_stall_hat)):.3e}"),
        "ok_f32_cholesky": ok_f32_stall,
        "used_f64_fallback": out_stall["used_f64_fallback"],
        "fallback_reason": out_stall["fallback_reason"],
        "rel_res_orig": float(f"{out_stall['rel_res_orig']:.3e}"),
        "rel_res_hat": float(f"{out_stall['rel_res_hat']:.3e}"),
        "forward_err_inf": float(f"{fwd_err_stall:.3e}"),
    }

    assert f32_succeeded_up_to_1e7 and f32_nonpositive_pivot_seen
    return {
        "status": "PASS",
        "kappa_hat_cliff_sweep": rows,
        "pcg_stall_fallback_case": stall_summary,
        "conditioning_note": (
            "At kappa_hat=1e12, f64 fallback achieves residual <= 1e-16 while forward error is "
            "O(kappa * eps_mach) ~ 3.5e-2; residual smallness does not imply small forward error."
        ),
    }


def probe_equilibration_near_zero_diagonal_guard() -> Dict[str, object]:
    """Verify dry-cell zero/near-zero diagonal floor clamp on a coupled 4x4 wet/dry M-matrix:
    unguarded scaling fails with inf/NaN, while clamping to diag_floor preserves symmetry and
    non-positive off-diagonals (EQ.1, EQ.3) but explicitly forfeits unit diagonal (EQ.2) on
    clamped dry cells (A_hat_ii = A_ii / diag_floor < 1)."""
    diag_floor = 1e-12
    # Cells 0,1 are dry/near-dry (A_ii = 0.0, 1e-15); cells 2,3 are wet (A_ii = 1e-2, 10.0)
    A = np.array([
        [0.0,    0.0,    0.0,    0.0],
        [0.0,    1e-15, -1e-16,  0.0],
        [0.0,   -1e-16,  1e-2,  -1e-3],
        [0.0,    0.0,   -1e-3,   10.0],
    ], dtype=np.float64)
    raw_diags = np.diag(A)

    with np.errstate(divide="ignore", invalid="ignore"):
        unguarded_s = 1.0 / np.sqrt(raw_diags)
        unguarded_A_hat = (unguarded_s[:, None] * A) * unguarded_s[None, :]
    assert not np.all(np.isfinite(unguarded_s)), "Expected inf on zero diagonal without guard"
    assert not np.all(np.isfinite(unguarded_A_hat)), "Expected NaN/inf in unguarded A_hat"

    clamped = np.maximum(raw_diags, diag_floor)
    guarded_s = 1.0 / np.sqrt(clamped)
    A_hat_guarded = (guarded_s[:, None] * A) * guarded_s[None, :]

    assert np.all(np.isfinite(guarded_s)) and np.all(guarded_s > 0.0)
    assert np.all(np.isfinite(A_hat_guarded))
    assert float(np.max(guarded_s)) <= 1.0 / math.sqrt(diag_floor) + 1e-9
    # EQ.1 (symmetry) and EQ.3 (off-diagonal sign) still hold under clamping
    assert float(np.max(np.abs(A_hat_guarded - A_hat_guarded.T))) == 0.0
    off_mask = ~np.eye(4, dtype=bool)
    assert bool(np.all(A_hat_guarded[off_mask] <= 0.0))

    # EQ.2 (unit diagonal) holds on unclamped wet cells (2, 3) ...
    wet_diag_err = float(np.max(np.abs(np.diag(A_hat_guarded)[2:] - 1.0)))
    assert wet_diag_err <= 1e-15
    # ... and is EXPLICITLY LOST on clamped dry cells (0, 1) where A_hat_ii = A_ii / diag_floor < 1
    assert A_hat_guarded[0, 0] == 0.0 and A_hat_guarded[0, 0] < 1.0
    assert abs(A_hat_guarded[1, 1] - (1e-15 / diag_floor)) <= 1e-12 and A_hat_guarded[1, 1] < 1.0

    return {
        "status": "PASS",
        "diag_floor": diag_floor,
        "unguarded_zero_diag_scale": str(unguarded_s[0]),
        "guarded_max_scale": float(np.max(guarded_s)),
        "wet_cells_unit_diag_err": float(f"{wet_diag_err:.3e}"),
        "clamped_dry_cell_diags": [float(A_hat_guarded[0, 0]), float(A_hat_guarded[1, 1])],
        "unit_diag_lost_on_clamped_cells": True,
        "symm_and_offdiag_sign_preserved": True,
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
    with strictly increasing storage V_i(h) = h + alpha_nl * (h^3 / (1 + h^2))."""
    def V(h: np.ndarray) -> np.ndarray:
        return h + alpha_nl * (h ** 3) / (1.0 + h ** 2)

    def dV(h: np.ndarray) -> np.ndarray:
        return 1.0 + alpha_nl * (3.0 * h ** 2 + h ** 4) / ((1.0 + h ** 2) ** 2)

    F = (V(z) - V(z_prev)) + T @ z - q
    J = np.diag(dV(z)) + T
    return F, J


def nonlinear_sw_residual_exact_rational(
    z: np.ndarray,
    z_prev: np.ndarray,
    T: np.ndarray,
    q: np.ndarray,
    alpha_nl: Fraction = Fraction(3, 10),
) -> List[Fraction]:
    """Evaluate F(z) in exact rational arithmetic on the exact IEEE-754 binary values of z."""
    n = len(z)
    z_r = [Fraction(float(v)) for v in z]
    zp_r = [Fraction(float(v)) for v in z_prev]
    q_r = [Fraction(float(v)) for v in q]
    T_r = [[Fraction(float(T[i, j])) for j in range(n)] for i in range(n)]

    def V_r(h: Fraction) -> Fraction:
        return h + alpha_nl * (h * h * h) / (Fraction(1) + h * h)

    out: List[Fraction] = []
    for i in range(n):
        flux = sum(T_r[i][j] * z_r[j] for j in range(n))
        out.append((V_r(z_r[i]) - V_r(zp_r[i])) + flux - q_r[i])
    return out


def probe_chord_newton_residual_gate_invariance() -> Dict[str, object]:
    """Verify fresh Newton vs stale Chord-Newton (factor cached at iter 0) both satisfy:
      - CN.1 per-cell & global conservation bounds (|∑ F| <= n * eps)
      - CN.2b coercive two-iterate root-distance bound (||z_fresh - z_chord||_inf <= (eps1+eps2)/alpha)
      - Finite-precision f64 residual drift vs exact rational Fraction evaluation."""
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

    # Exact rational comparison to quantify finite-precision f64 residual drift
    F_fresh_exact = nonlinear_sw_residual_exact_rational(z_fresh, z_prev, T, q)
    F_chord_exact = nonlinear_sw_residual_exact_rational(z_chord, z_prev, T, q)
    drift_fresh = max(abs(float(F_fresh_exact[i] - Fraction(float(F_fresh[i])))) for i in range(n))
    drift_chord = max(abs(float(F_chord_exact[i] - Fraction(float(F_chord[i])))) for i in range(n))
    exact_inf_chord = max(abs(float(v)) for v in F_chord_exact)
    exact_glob_chord = abs(float(sum(F_chord_exact)))

    # CN.2b coercivity modulus alpha >= 1.0 (dV/dz >= 1.0 and T is diagonally dominant)
    alpha_coercive = 1.0
    cn2b_bound = (inf_fresh + inf_chord) / alpha_coercive

    assert inf_fresh <= eps and inf_chord <= eps
    assert exact_inf_chord <= eps
    assert glob_fresh <= n * eps and glob_chord <= n * eps and exact_glob_chord <= n * eps
    assert root_diff <= cn2b_bound + 1e-15, f"CN.2b bound violated: {root_diff} > {cn2b_bound}"
    assert drift_fresh <= 1e-14 and drift_chord <= 1e-14, (
        f"f64-vs-exact residual drift unexpectedly large: {drift_fresh}, {drift_chord}"
    )
    return {
        "status": "PASS",
        "eps": eps,
        "fresh_iters": fresh_iters,
        "chord_iters": chord_iters,
        "inf_res_fresh": float(f"{inf_fresh:.3e}"),
        "inf_res_chord": float(f"{inf_chord:.3e}"),
        "global_mass_defect_chord": float(f"{glob_chord:.3e}"),
        "exact_global_mass_defect_chord": float(f"{exact_glob_chord:.3e}"),
        "global_bound_n_eps": n * eps,
        "root_diff_inf": float(f"{root_diff:.3e}"),
        "cn2b_bound_inf": float(f"{cn2b_bound:.3e}"),
        "f64_vs_exact_max_drift_fresh": float(f"{drift_fresh:.3e}"),
        "f64_vs_exact_max_drift_chord": float(f"{drift_chord:.3e}"),
    }


def _wetting_storage_and_deriv(h: np.ndarray, a_dry: float, a_wet: float, width: float) -> Tuple[np.ndarray, np.ndarray]:
    """Smooth steep wetting transition in storage derivative from a_dry (h << 0) to a_wet (h >> 0)."""
    s = h / width
    # Stable softplus: width * log(1 + exp(h/width))
    sp = np.where(s > 30.0, h, width * np.log1p(np.exp(np.clip(s, -60.0, 30.0))))
    sig = 1.0 / (1.0 + np.exp(np.clip(-s, -60.0, 60.0)))
    V = a_dry * h + (a_wet - a_dry) * sp
    dV = a_dry + (a_wet - a_dry) * sig
    return V, dV


def probe_chord_newton_wetting_front_jump_c8() -> Dict[str, object]:
    """Exercise all three regimes for Chord-Newton contraction & adaptive refactorization:
      A. Linear contraction (rho = 0.25) matching CN.3-CN.6.
      B. Genuine nonlinear k_max cap trigger (k_max = 6): slow stale chord (rho_est < 0.8)
         hits k_max without reaching tol, refactors J(z_k), and converges below 1e-12.
      C. Genuine nonlinear Control C8 wetting-front jump: stale factor diverges across a
         dry-to-wet diagonal jump (a_dry = 1e-2 -> a_wet = 10.0), tripping rho_crit = 0.8
         and recovering nonlinear convergence <= 1e-12 after refactoring J(z_k)."""
    # Part A: Linear contraction regime matching CN.3-CN.6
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

    # Part B: Genuine nonlinear k_max cap trigger (k_max = 6, rho_crit = 0.8)
    tol = 1e-12
    k_max = 6
    rho_crit = 0.8
    T_b = np.array([[0.2, -0.1], [-0.1, 0.2]], dtype=np.float64)
    z_prev_b = np.array([0.0, 0.0], dtype=np.float64)
    q_b = np.array([2.0, 0.5], dtype=np.float64)

    def eval_b(z: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        return nonlinear_sw_residual_and_jac(z, z_prev_b, T_b, q_b, alpha_nl=0.7)

    z_b = z_prev_b.copy()
    F_b, J_b = eval_b(z_b)
    L_b = np.linalg.cholesky(J_b)
    stale_steps = 0
    k_max_triggered = False
    rho_crit_triggered_b = False
    max_ratio_before_kmax = 0.0
    total_iters_b = 0
    for _ in range(30):
        res_prev = float(np.linalg.norm(F_b, ord=np.inf))
        if res_prev <= tol:
            break
        dz = solve_cholesky_apply_f64(L_b, -F_b)
        z_b = z_b + dz
        F_b, J_b = eval_b(z_b)
        res_next = float(np.linalg.norm(F_b, ord=np.inf))
        ratio = res_next / max(res_prev, 1e-30)
        stale_steps += 1
        total_iters_b += 1
        if res_next <= tol:
            break
        if ratio >= rho_crit:
            rho_crit_triggered_b = True
            L_b = np.linalg.cholesky(J_b)
            stale_steps = 0
        elif stale_steps >= k_max:
            k_max_triggered = True
            L_b = np.linalg.cholesky(J_b)
            stale_steps = 0
        else:
            max_ratio_before_kmax = max(max_ratio_before_kmax, ratio)

    res_b_final = float(np.linalg.norm(F_b, ord=np.inf))
    assert k_max_triggered, "Expected slow stale chord to hit k_max refactorization cap"
    assert not rho_crit_triggered_b, "Part B should trigger k_max cap, not rho_crit"
    assert res_b_final <= tol

    # Part C: Genuine nonlinear Control C8 wetting-front jump hitting rho_crit = 0.8
    T_c = np.array([[0.2, -0.1], [-0.1, 0.2]], dtype=np.float64)
    z_prev_c = np.array([-0.5, 1.0], dtype=np.float64)
    q_c = np.array([2.5, 0.0], dtype=np.float64)

    def eval_c(z: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        V, dV = _wetting_storage_and_deriv(z, a_dry=1e-2, a_wet=10.0, width=0.05)
        Vp, _ = _wetting_storage_and_deriv(z_prev_c, a_dry=1e-2, a_wet=10.0, width=0.05)
        F = (V - Vp) + T_c @ (z - z_prev_c) - q_c
        J = np.diag(dV) + T_c
        return F, J

    z_c = z_prev_c.copy()
    F_c, J0_c = eval_c(z_c)
    L_c = np.linalg.cholesky(J0_c)
    res_c_0 = float(np.linalg.norm(F_c, ord=np.inf))
    # First stale chord step uses dry-cell J0_c and overshoots across the wetting front!
    dz0 = solve_cholesky_apply_f64(L_c, -F_c)
    z_c = z_c + dz0
    F_c, J1_c = eval_c(z_c)
    res_c_1 = float(np.linalg.norm(F_c, ord=np.inf))
    c8_jump_ratio = res_c_1 / res_c_0
    assert c8_jump_ratio > 10.0, f"Expected nonlinear C8 wetting-front blow-up (>10x), got {c8_jump_ratio}"

    # Spectral radius of linear iteration matrix I - J_dry^{-1} J_wet at z_1 confirms C8 jump
    rho_jump_linear = float(np.linalg.norm(np.eye(2) - np.linalg.inv(J0_c) @ J1_c, ord=np.inf))
    assert rho_jump_linear > 10.0

    # Adaptive rho_crit trigger refactors the actual nonlinear Jacobian J(z_k) and converges
    c8_rho_crit_triggered = c8_jump_ratio >= rho_crit
    assert c8_rho_crit_triggered
    L_c = np.linalg.cholesky(J1_c)
    c8_iters_after_refactor = 0
    for _ in range(25):
        res_curr = float(np.linalg.norm(F_c, ord=np.inf))
        if res_curr <= tol:
            break
        dz = solve_cholesky_apply_f64(L_c, -F_c)
        z_c = z_c + dz
        F_c, Jk_c = eval_c(z_c)
        res_next = float(np.linalg.norm(F_c, ord=np.inf))
        c8_iters_after_refactor += 1
        if res_next > rho_crit * res_curr:
            L_c = np.linalg.cholesky(Jk_c)
    res_c_final = float(np.linalg.norm(F_c, ord=np.inf))
    assert res_c_final <= tol, f"Nonlinear C8 recovery failed: {res_c_final}"

    return {
        "status": "PASS",
        "contraction_rho": rho,
        "k_max": k_max,
        "k_max_refactor_triggered": k_max_triggered,
        "k_max_case_total_iters": total_iters_b,
        "k_max_case_final_res_inf": float(f"{res_b_final:.3e}"),
        "c8_wetting_jump_linear_rho": round(rho_jump_linear, 2),
        "c8_nonlinear_residual_jump_ratio": round(c8_jump_ratio, 2),
        "c8_rho_crit_refactor_triggered": c8_rho_crit_triggered,
        "c8_iters_after_refactor": c8_iters_after_refactor,
        "c8_final_nonlinear_residual_inf": float(f"{res_c_final:.3e}"),
    }


def probe_chord_newton_pass0_exit_bypass_falsifier() -> Dict[str, object]:
    """Falsifier faithfully reproducing `ras-commander-fast-unsteady (feat/p06-gpu-dw-amg @ 6fff80f)
    crates/fast-unsteady-2d/src/dw.rs:824-844,929-931`:
      - At inner_iterations == 0, wet cell 0 has zero residual (residual_depth == 0 < volume_tolerance),
        while dry cell 1 (z_1 <= invert_1, excluded from residual_depth at dw.rs:826) has nonzero inflow
        (maximum_volume_residual > 0).
      - dw.rs:929 sets accepted_before_correction = Some(0.0).
      - The unconditional first solve wets dry cell 1 across a non-smooth storage kink (A_dry -> A_wet),
        creating a large post-wetting wet-cell residual depth >> volume_tolerance.
      - dw.rs:841 terminates the inner loop on accepted_before.is_some() without re-testing the
        post-wetting residual; enforcing a post-solve residual gate eliminates the defect."""
    invert = np.array([0.0, 0.0], dtype=np.float64)
    a_dry = 0.05
    a_wet = 10.0
    T = np.array([[0.2, -0.2], [-0.2, 0.2]], dtype=np.float64)
    z_prev = np.array([1.0, 0.0], dtype=np.float64)  # cell 0 wet (>0), cell 1 dry (==0)
    q = np.array([0.0, 0.5], dtype=np.float64)       # inflow onto dry cell 1
    volume_tolerance = 1e-6
    eps = 1e-10

    def eval_wet_dry(z: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        V = np.zeros(2, dtype=np.float64)
        dV = np.zeros(2, dtype=np.float64)
        area = np.zeros(2, dtype=np.float64)
        for i in range(2):
            h = z[i] - invert[i]
            if h > 0.0:
                V[i] = a_wet * h + 2.0 * (h ** 2)
                dV[i] = a_wet + 4.0 * h
                area[i] = dV[i]
            else:
                V[i] = 0.0
                dV[i] = a_dry  # regularized dry-cell diagonal floor
                area[i] = a_dry
        Vp = np.array([a_wet * 1.0 + 2.0 * 1.0, 0.0], dtype=np.float64)
        F = (V - Vp) + T @ (z - z_prev) - q
        J = np.diag(dV) + T
        return F, J, area

    def wet_cell_residual_depth(z: np.ndarray, F: np.ndarray, area: np.ndarray) -> float:
        # Exact dw.rs:824-831 scan: only wet cells (current > minimum_elevation) enter residual_depth
        rd = 0.0
        for i in range(2):
            if z[i] > invert[i]:
                rd = max(rd, abs(float(F[i])) / float(area[i]))
        return rd

    # Pre-solve scan at inner_iterations == 0
    F0, J0, area0 = eval_wet_dry(z_prev)
    max_vol_res_before = float(np.linalg.norm(F0, ord=np.inf))
    rd_before = wet_cell_residual_depth(z_prev, F0, area0)
    assert rd_before < volume_tolerance, f"Pre-solve wet residual must be in tolerance, got {rd_before}"
    assert max_vol_res_before > 0.0, "Nonzero dry-cell balance is required so pass 0 executes a solve"

    # dw.rs:929-930 fires: accepted_before_correction = Some(rd_before)
    accepted_before_correction = rd_before if rd_before < volume_tolerance else None
    assert accepted_before_correction is not None

    # Unconditional first solve (using dry-cell Jacobian on cell 1) wets cell 1!
    z1 = z_prev + np.linalg.solve(J0, -F0)
    assert z1[1] > invert[1], f"Expected first solve to wet dry cell 1, got z1[1]={z1[1]}"
    F1, _, area1 = eval_wet_dry(z1)
    rd_after_bypass = wet_cell_residual_depth(z1, F1, area1)
    vol_res_after_bypass = float(np.linalg.norm(F1, ord=np.inf))
    # Exiting on accepted_before.is_some() (dw.rs:841) leaves a post-wetting wet-cell defect >> tol!
    assert rd_after_bypass > 1e5 * volume_tolerance, (
        f"Expected large post-wetting residual depth after dw.rs:929 bypass, got {rd_after_bypass}"
    )

    # Enforcing post-solve residual gate (requiring both |F|_inf <= eps and rd <= volume_tolerance)
    z = z1.copy()
    iters = 1
    for _ in range(20):
        Fk, Jk, areak = eval_wet_dry(z)
        rdk = wet_cell_residual_depth(z, Fk, areak)
        if float(np.linalg.norm(Fk, ord=np.inf)) <= eps and rdk < volume_tolerance:
            break
        z = z + np.linalg.solve(Jk, -Fk)
        iters += 1
    F_final, _, area_final = eval_wet_dry(z)
    final_vol_res = float(np.linalg.norm(F_final, ord=np.inf))
    final_rd = wet_cell_residual_depth(z, F_final, area_final)
    assert final_vol_res <= eps and final_rd < volume_tolerance

    return {
        "status": "PASS",
        "source_pointer": "ras-commander-fast-unsteady (feat/p06-gpu-dw-amg @ 6fff80f) crates/fast-unsteady-2d/src/dw.rs:824-844,929-931",
        "pre_solve_wet_residual_depth": rd_before,
        "pre_solve_max_volume_residual": max_vol_res_before,
        "dry_cell_wetted_stage": round(float(z1[1]), 4),
        "post_bypass_wet_residual_depth": float(f"{rd_after_bypass:.3e}"),
        "post_bypass_volume_residual_inf": float(f"{vol_res_after_bypass:.3e}"),
        "gated_final_wet_residual_depth": float(f"{final_rd:.3e}"),
        "gated_final_volume_residual_inf": float(f"{final_vol_res:.3e}"),
        "gated_iters": iters,
    }


# ---------------------------------------------------------------------------
# Module 3 Probes: SubtreeDisjointCommutativity
# ---------------------------------------------------------------------------

def build_etree_spd_matrix() -> Tuple[np.ndarray, Dict[int, List[int]]]:
    """Construct a 15-column sparse SPD matrix whose elimination tree is a complete
    4-level binary tree (leaves 0..7 -> internal 8..11 -> internal 12..13 -> root 14)."""
    n = 15
    children: Dict[int, List[int]] = {
        0: [], 1: [], 2: [], 3: [], 4: [], 5: [], 6: [], 7: [],
        8: [0, 1], 9: [2, 3], 10: [4, 5], 11: [6, 7],
        12: [8, 9], 13: [10, 11],
        14: [12, 13],
    }
    rng = np.random.default_rng(20261210)
    A = np.zeros((n, n), dtype=np.float64)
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
    """Generate a random valid topological schedule (every child before its parent)."""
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


def execute_etree_multithreaded(
    A: np.ndarray,
    children: Dict[int, List[int]],
    desc: Dict[int, List[int]],
    rng: random.Random,
    max_workers: int = 4,
) -> Tuple[np.ndarray, List[int]]:
    """Execute independent elimination-tree subtrees concurrently across real OS threads
    via concurrent.futures.ThreadPoolExecutor with child->parent Future dependency barriers."""
    n = A.shape[0]
    L = np.zeros((n, n), dtype=np.float64)
    completion_order: List[int] = []
    jitters = {j: rng.uniform(0.0, 0.0008) for j in range(n)}

    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        futures: Dict[int, concurrent.futures.Future] = {}

        def submit_node(j: int) -> concurrent.futures.Future:
            if j in futures:
                return futures[j]
            child_futs = [submit_node(c) for c in children[j]]

            def run_col() -> int:
                for cf in child_futs:
                    cf.result()
                time.sleep(jitters[j])
                left_looking_column_update(A, L, j, desc[j])
                completion_order.append(j)
                return j

            fut = pool.submit(run_col)
            futures[j] = fut
            return fut

        root_fut = submit_node(n - 1)
        root_fut.result()

    return L, completion_order


def probe_subtree_etree_schedule_bit_determinism() -> Dict[str, object]:
    """Verify 0-ULP bit-for-bit identical IEEE-754 float64 Cholesky factors across:
      1. 50 distinct random sequential topological schedules on a 15-col binary e-tree.
      2. 10 real multi-threaded ThreadPoolExecutor (4 workers) DAG-scheduled runs with jitter."""
    A, children = build_etree_spd_matrix()
    n = A.shape[0]
    desc = {j: all_descendants(children, j) for j in range(n)}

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

    # Real multi-threaded ThreadPoolExecutor runs across 4 worker threads
    mt_trials = 10
    mt_distinct_orders = set()
    mt_max_ulp_diff = 0
    for _ in range(mt_trials):
        L_mt, comp_order = execute_etree_multithreaded(A, children, desc, rng, max_workers=4)
        mt_distinct_orders.add(tuple(comp_order))
        bits_mt = L_mt.view(np.uint64)
        ulp_mt = int(np.max(np.abs(bits_mt.astype(np.int64) - ref_bits.astype(np.int64))))
        mt_max_ulp_diff = max(mt_max_ulp_diff, ulp_mt)
        assert np.array_equal(bits_mt, ref_bits), (
            f"Multi-threaded bit mismatch on order {comp_order}: ulp={ulp_mt}"
        )

    assert len(distinct_schedules) >= 40, "Expected diverse random topological schedules"
    assert len(mt_distinct_orders) >= 2, "Expected distinct multi-threaded completion orders"
    return {
        "status": "PASS",
        "schedules_tested": 50,
        "distinct_schedules": len(distinct_schedules),
        "max_ulp_diff": max_ulp_diff,
        "multithreaded_trials": mt_trials,
        "multithreaded_workers": 4,
        "multithreaded_distinct_orders": len(mt_distinct_orders),
        "multithreaded_max_ulp_diff": mt_max_ulp_diff,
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
    """Falsifier for ancestor dependency barrier: running parent 8 before child 1
    while child 0 has already run (single-edge violation of W_1 cap R_8 != empty)
    corrupts the Cholesky factor."""
    A, children = build_etree_spd_matrix()
    n = A.shape[0]
    desc = {j: all_descendants(children, j) for j in range(n)}

    # Single-edge invalid schedule: child 0 precedes parent 8, ONLY child 1 -> parent 8 is violated
    bad_sched = [0, 8, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14]
    L_bad = np.zeros((n, n), dtype=np.float64)
    for j in bad_sched:
        left_looking_column_update(A, L_bad, j, desc[j])
    bad_err = float(np.linalg.norm(L_bad @ L_bad.T - A, ord=np.inf))
    assert bad_err > 1e-3, f"Expected single-edge dependency violation to corrupt factor, got {bad_err}"
    return {
        "status": "PASS",
        "violated_edge": "child=1 -> parent=8 (single-edge violation)",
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
