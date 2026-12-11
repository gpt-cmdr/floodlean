#!/usr/bin/env python3
"""Standalone deterministic L1 MODEL-LEVEL probes for domains/fluvial_pluvial.

Claim rung: these are standalone model probes (exact integer / `fractions.Fraction` arithmetic on
small synthetic graphs, components and hydrographs) of the mathematical models frozen in
`FloodLeanFluvialPluvial/Spec/`. They are NOT compiled-engine L2 differential tests: no hydraulic
engine binary and no HEC-RAS HDF file is read or executed here, and the reference Python
delineation code is re-implemented in miniature rather than imported. Compiled-engine L2 parity
remains pending.

Each probe is named in an Abstraction & Placeholder Ledger row of a `Spec/*.lean` header.
Run with:  PYTHONDONTWRITEBYTECODE=1 python -I -B domains/fluvial_pluvial/probes/probe_fluvial_pluvial.py
Standard library only; fixed seeds; exit code 0 iff every probe passes.
"""

from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction as Fr

RESULTS: list[tuple[str, bool, str]] = []

U, F, P, A = "unclassified", "fluvial", "pluvial", "ambiguous"
LABELS = (U, F, P, A)


def record(name: str, ok: bool, detail: str) -> None:
    RESULTS.append((name, ok, detail))
    print("[%s] %s: %s" % ("PASS" if ok else "FAIL", name, detail))


# ---------------------------------------------------------------- label lattice (Spec/Labels.lean)

def join(a: str, b: str) -> str:
    if a == U:
        return b
    if b == U:
        return a
    if a == b and a in (F, P):
        return a
    return A


def swap(a: str) -> str:
    return {F: P, P: F}.get(a, a)


def fold_join(x: str, ls) -> str:
    for l in ls:
        x = join(x, l)
    return x


# ---------------------------------------------------------------- region growth (Family 1)

def random_graph(rng: random.Random, n: int, p: float) -> dict[int, list[int]]:
    adj = {i: [] for i in range(n)}
    for i in range(n - 1):  # spanning path keeps the graph connected
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    for i in range(n):
        for j in range(i + 2, n):
            if rng.random() < p:
                adj[i].append(j)
                adj[j].append(i)
    return adj


def boundary_pairs(adj, times, delta_t):
    """Reference rule: unordered adjacent pairs whose peak times differ by at least delta_t."""
    pairs = set()
    for c, nbrs in adj.items():
        for n in nbrs:
            if abs(times[c] - times[n]) >= delta_t:
                pairs.add(tuple(sorted((c, n))))
    return sorted(pairs)


def seed_reference(pairs, times):
    """Order-invariant reference seeding: later peak -> fluvial, earlier -> pluvial, both -> ambiguous."""
    evidence: dict[int, set[str]] = {}
    for c1, c2 in sorted(pairs):
        if times[c1] == times[c2]:
            continue
        later, earlier = (c1, c2) if times[c1] > times[c2] else (c2, c1)
        evidence.setdefault(later, set()).add(F)
        evidence.setdefault(earlier, set()).add(P)
    return {c: (next(iter(s)) if len(s) == 1 else A) for c, s in evidence.items()}


def seed_queue(ordered_pairs, n):
    """Queue seeding (Spec `seedLabels`): fold (later, F), (earlier, P) proposals with join."""
    lab = [U] * n
    for later, earlier in ordered_pairs:
        lab[later] = join(lab[later], F)
        lab[earlier] = join(lab[earlier], P)
    return lab


def grow_python(adj, times, tol, labels):
    """Set-based simultaneous growth, mirroring the reference implementation's loop."""
    lab = list(labels)
    ff = {c for c in range(len(lab)) if lab[c] == F}
    pf = {c for c in range(len(lab)) if lab[c] == P}
    iters = 0
    waves = []
    while ff or pf:
        iters += 1
        nf = {n for c in ff for n in adj[c] if lab[n] == U and abs(times[c] - times[n]) <= tol}
        np_ = {n for c in pf for n in adj[c] if lab[n] == U and abs(times[c] - times[n]) <= tol}
        amb = nf & np_
        for c in amb:
            lab[c] = A
        for c in nf - amb:
            lab[c] = F
        for c in np_ - amb:
            lab[c] = P
        waves.append(list(lab))
        ff, pf = nf - amb, np_ - amb
    return lab, iters, waves


def grow_queue(adj, times, tol, labels, rng):
    """Queue-based growth: shuffled frontier and neighbour order, proposals merged with join into
    the snapshot (Spec `queueStep` with a `CanonicalEnumerator`)."""
    lab = list(labels)
    ff = [c for c in range(len(lab)) if lab[c] == F]
    pf = [c for c in range(len(lab)) if lab[c] == P]
    waves = []
    while ff or pf:
        snap = list(lab)
        props = []
        for front, tag in ((ff, F), (pf, P)):
            for c in front:
                for n in adj[c]:
                    if snap[n] == U and abs(times[c] - times[n]) <= tol:
                        props.append((n, tag))
        rng.shuffle(props)
        props += rng.sample(props, len(props) // 2) if props else []  # duplicates are harmless
        new = list(snap)
        for n, tag in props:
            new[n] = join(new[n], tag)
        waves.append(list(new))
        ff = [c for c in range(len(lab)) if snap[c] == U and new[c] == F]
        pf = [c for c in range(len(lab)) if snap[c] == U and new[c] == P]
        lab = new
    return lab, waves


def finalize(lab):
    return [A if l == U else l for l in lab]


def probe_pf_join_semilattice_exact() -> None:
    ok = True
    for a, b in itertools.product(LABELS, repeat=2):
        ok &= join(a, b) == join(b, a)
    for a, b, c in itertools.product(LABELS, repeat=3):
        ok &= join(join(a, b), c) == join(a, join(b, c))
    for a in LABELS:
        ok &= join(a, a) == a and join(a, U) == a and join(U, a) == a and swap(swap(a)) == a
    n_lists = 0
    for k in range(5):
        for ls in itertools.product(LABELS, repeat=k):
            for x in LABELS:
                n_lists += 1
                canon = fold_join(x, sorted(set(ls)))
                ok &= fold_join(x, ls) == canon
    record("probe_pf_join_semilattice_exact", ok,
           "comm/assoc/idem/identity exhaustive over 4 labels; fold = fold over member set on %d (start, list) cases (341 lists x 4 starts)" % n_lists)


def probe_pf_queue_order_permutation_sweep() -> None:
    rng = random.Random(11)
    trials, perms = 0, 0
    ok = True
    for _ in range(200):
        n = rng.randint(1, 4)
        props = [(rng.randrange(n), rng.choice((F, P, A, U))) for _ in range(rng.randint(0, 6))]
        start = [rng.choice(LABELS) for _ in range(n)]
        ref = None
        for perm in itertools.permutations(props):
            lab = list(start)
            for c, t in perm:
                lab[c] = join(lab[c], t)
            perms += 1
            ref = lab if ref is None else ref
            ok &= lab == ref
        dup = props + props[: len(props) // 2]
        lab = list(start)
        for c, t in dup:
            lab[c] = join(lab[c], t)
        ok &= lab == ref
        trials += 1
    record("probe_pf_queue_order_permutation_sweep", ok,
           "%d proposal lists, %d full permutations + duplicated lists: identical queue results" % (trials, perms))


def probe_pf_python_vs_queue_equivalence() -> None:
    rng = random.Random(7)
    ok, total_cells, total_amb, contested_growth = True, 0, 0, 0
    # Deterministic contested-growth control: raw pre-finalized growth must yield [F, A, P]
    # (catches any A -> U mutation that finalization alone would mask).
    c_adj = {0: [1], 1: [0, 2], 2: [1]}
    c_times = [10, 10, 10]
    c_init = [F, U, P]
    c_py, _, c_py_waves = grow_python(c_adj, c_times, 1, c_init)
    ok &= c_py == [F, A, P]
    c_rng = random.Random(700)
    for _rep in range(3):
        c_q, c_q_waves = grow_queue(c_adj, c_times, 1, c_init, c_rng)
        ok &= c_q == c_py and c_q_waves == c_py_waves and finalize(c_q) == finalize(c_py)
    for trial in range(150):
        n = rng.randint(4, 40)
        adj = random_graph(rng, n, 0.08)
        times = [rng.choice(range(0, 49)) for _ in range(n)]  # whole hours
        pairs = boundary_pairs(adj, times, delta_t=12)
        seeds = seed_reference(pairs, times)
        labels = [seeds.get(c, U) for c in range(n)]
        py, _, py_waves = grow_python(adj, times, 1, labels)
        contested_growth += sum(1 for s, r in zip(labels, py) if s == U and r == A)
        for _rep in range(3):
            q, q_waves = grow_queue(adj, times, 1, labels, rng)
            ok &= q == py and q_waves == py_waves and finalize(q) == finalize(py)
        total_cells += n
        total_amb += finalize(py).count(A)
    ok &= contested_growth > 0
    record("probe_pf_python_vs_queue_equivalence", ok,
           "contested-growth control + 150 random meshes (%d cells, %d contested U->A growth cells, %d finalized ambiguous): raw pre-finalized states and per-wave traces identical across 3 shuffled queue runs"
           % (total_cells, contested_growth, total_amb))


def probe_pf_seed_pair_order_invariance() -> None:
    rng = random.Random(5)
    ok, n_conf = True, 0
    for _ in range(200):
        n = rng.randint(3, 30)
        adj = random_graph(rng, n, 0.1)
        times = [rng.randrange(0, 49) for _ in range(n)]
        pairs = boundary_pairs(adj, times, 12)
        ref = seed_reference(pairs, times)
        ref_lab = [ref.get(c, U) for c in range(n)]
        ordered = [((a, b) if times[a] > times[b] else (b, a)) for a, b in pairs if times[a] != times[b]]
        for _rep in range(4):
            shuffled = ordered[:] + rng.sample(ordered, len(ordered) // 3)
            rng.shuffle(shuffled)
            ok &= seed_queue(shuffled, n) == ref_lab
        n_conf += ref_lab.count(A)
    record("probe_pf_seed_pair_order_invariance", ok,
           "200 meshes x 4 shuffled/duplicated pair lists match the order-invariant reference seeding (%d ambiguous seeds)" % n_conf)


def probe_pf_partition_completeness() -> None:
    rng = random.Random(3)
    ok, max_iter_ratio = True, 0.0
    for _ in range(200):
        n = rng.randint(1, 50)
        adj = random_graph(rng, n, 0.05)
        times = [rng.randrange(0, 49) for _ in range(n)]
        seeds = seed_reference(boundary_pairs(adj, times, 12), times)
        lab, iters, _ = grow_python(adj, times, 2, [seeds.get(c, U) for c in range(n)])
        fin = finalize(lab)
        counts = [fin.count(l) for l in (F, P, A)]
        ok &= U not in fin and sum(counts) == n and iters <= n + 1
        max_iter_ratio = max(max_iter_ratio, iters / (n + 1))
    record("probe_pf_partition_completeness", ok,
           "200 meshes: |F| + |P| + |A| = n, no unclassified after finalize, iterations <= n + 1 (max ratio %.3f)" % max_iter_ratio)


def probe_pf_fcfs_order_dependence_falsifier() -> None:
    def fcfs(props, n):
        lab = [U] * n
        for c, t in props:
            if lab[c] == U:
                lab[c] = t
        return lab

    w1, w2 = [(0, F), (0, P)], [(0, P), (0, F)]
    witness = fcfs(w1, 1) == [F] and fcfs(w2, 1) == [P] and seed_queue([(0, 0)], 1) == [A]
    witness &= fold_join(U, [F, P]) == A and fold_join(U, [P, F]) == A
    rng = random.Random(13)
    differ = 0
    for _ in range(300):
        n = rng.randint(2, 20)
        adj = random_graph(rng, n, 0.1)
        times = [rng.randrange(0, 49) for _ in range(n)]
        pairs = boundary_pairs(adj, times, 12)
        props = []
        for a, b in pairs:
            if times[a] != times[b]:
                later, earlier = (a, b) if times[a] > times[b] else (b, a)
                props += [(later, F), (earlier, P)]
        rev = list(reversed(props))
        differ += fcfs(props, n) != fcfs(rev, n)
    ok = witness and differ > 0
    record("probe_pf_fcfs_order_dependence_falsifier", ok,
           "PF.23 witness: FCFS gives F vs P, join gives A in both orders; FCFS seeding differs under reversal on %d/300 meshes" % differ)


def probe_pf_priority_key_tiebreak() -> None:
    rng = random.Random(17)
    ok_inj, tie_order_dep = True, 0
    for _ in range(300):
        offers = [(rng.randrange(0, 5), rng.choice((0, 1)), rng.randrange(100)) for _ in range(rng.randint(1, 6))]
        offers = list(dict.fromkeys(offers))
        key = lambda o: (o[0], o[1], o[2])  # injective canonical key (time, label tag, cell id)
        winners = {min(rng.sample(offers, len(offers)), key=key) for _ in range(6)}
        ok_inj &= len(winners) == 1
        weak = lambda o: o[0]  # time only: ties broken by enumeration order (first minimum wins)
        weak_winners = {min(rng.sample(offers, len(offers)), key=weak) for _ in range(6)}
        tie_order_dep += len(weak_winners) > 1
    ok = ok_inj and tie_order_dep > 0
    record("probe_pf_priority_key_tiebreak", ok,
           "injective key: unique winner under 6 shuffles x 300 lists; time-only key is order-dependent on %d/300" % tie_order_dep)


# ---------------------------------------------------------------- area filter (Family 2)

def flip_components(area, A_min, lab):
    return [swap(l) if area[c] < A_min else l for c, l in enumerate(lab)]


def absorb_components(adj, area, A_min, lab):
    out = []
    for c, l in enumerate(lab):
        if area[c] < A_min and l in (F, P):
            qf = sum(area[d] for d in adj[c] if area[d] >= A_min and lab[d] == F)
            qp = sum(area[d] for d in adj[c] if area[d] >= A_min and lab[d] == P)
            out.append(F if qp < qf else P if qf < qp else l)
        else:
            out.append(l)
    return out


def components(cell_adj, lab):
    """Equal-label connected components (re-dissolve)."""
    comp = [-1] * len(lab)
    k = 0
    for s in range(len(lab)):
        if comp[s] >= 0:
            continue
        stack = [s]
        comp[s] = k
        while stack:
            c = stack.pop()
            for d in cell_adj[c]:
                if comp[d] < 0 and lab[d] == lab[c]:
                    comp[d] = k
                    stack.append(d)
        k += 1
    return comp, k


def redissolve_pass(cell_adj, cell_area, A_min, lab, mode):
    comp, k = components(cell_adj, lab)
    carea = [Fr(0)] * k
    clab = [None] * k
    cadj = [set() for _ in range(k)]
    for c, l in enumerate(lab):
        carea[comp[c]] += cell_area[c]
        clab[comp[c]] = l
        for d in cell_adj[c]:
            if comp[d] != comp[c]:
                cadj[comp[c]].add(comp[d])
    if mode == "flip":
        new_c = flip_components(carea, A_min, clab)
    else:
        new_c = absorb_components([sorted(s) for s in cadj], carea, A_min, clab)
    return [new_c[comp[c]] for c in range(len(lab))]


def probe_af_flip_oscillation_c4() -> None:
    area, A_min, L0 = [Fr(1), Fr(1)], Fr(2), [F, P]
    L1 = flip_components(area, A_min, L0)
    L2 = flip_components(area, A_min, L1)
    comp_ok = L1 == [P, F] and L2 == L0 and L2 != L1
    cell_adj = {0: [1], 1: [0]}
    C1 = redissolve_pass(cell_adj, [Fr(1), Fr(1)], Fr(2), [F, P], "flip")
    C2 = redissolve_pass(cell_adj, [Fr(1), Fr(1)], Fr(2), C1, "flip")
    cell_ok = C1 == [P, F] and C2 == [F, P]
    # Period-2 orbit persists for many passes on the re-dissolved 2-cell mesh.
    orbit = [F, P]
    seq = []
    for _ in range(6):
        orbit = redissolve_pass(cell_adj, [Fr(1), Fr(1)], Fr(2), orbit, "flip")
        seq.append("".join(x[0].upper() for x in orbit))
    ok = comp_ok and cell_ok and seq == ["PF", "FP"] * 3
    record("probe_af_flip_oscillation_c4", ok,
           "C4: components FP -> %s -> %s; re-dissolved 2-cell orbit %s (period 2, never idempotent)"
           % ("".join(x[0].upper() for x in L1), "".join(x[0].upper() for x in L2), ",".join(seq)))


def probe_af_absorb_idempotency_random() -> None:
    # Active deterministic oracle: strict majority flip, exact tie, and area == A_min boundary.
    g_oracle = {0: [1, 2], 1: [0], 2: [0]}
    strict_flip = absorb_components(g_oracle, [Fr(1), Fr(5), Fr(2)], Fr(2), [F, P, F])
    exact_tie = absorb_components(g_oracle, [Fr(1), Fr(4), Fr(4)], Fr(2), [F, P, F])
    exact_thresh = absorb_components({0: [1], 1: [0]}, [Fr(2), Fr(10)], Fr(2), [F, P])
    ok = (
        strict_flip == [P, P, F]
        and exact_tie == [F, P, F]
        and exact_thresh == [F, P]
    )
    rng = random.Random(23)
    changed, trials = 0, 0
    for _ in range(400):
        k = rng.randint(1, 12)
        g = random_graph(rng, k, 0.25)
        area = [Fr(rng.randint(0, 8)) for _ in range(k)]
        A_min = Fr(rng.randint(1, 6))
        lab = [rng.choice((F, P, A, U)) for _ in range(k)]
        L1 = absorb_components(g, area, A_min, lab)
        L2 = absorb_components(g, area, A_min, L1)
        ok &= L2 == L1
        for c in range(k):
            if area[c] >= A_min or lab[c] not in (F, P):
                expected = lab[c]
            else:
                af = sum((area[d] for d in g[c] if area[d] >= A_min and lab[d] == F), Fr(0))
                ap = sum((area[d] for d in g[c] if area[d] >= A_min and lab[d] == P), Fr(0))
                expected = F if af > ap else (P if ap > af else lab[c])
            ok &= L1[c] == expected
            if L1[c] != lab[c]:
                changed += 1
                ok &= area[c] < A_min and any(area[d] >= A_min and lab[d] == L1[c] for d in g[c])
        trials += 1
    ok &= changed > 0
    record("probe_af_absorb_idempotency_random", ok,
           "active strict-flip/tie/area=A oracle + %d random component graphs: F(F(L)) = F(L), exact majority oracle match, %d changes all backed by a qualifying neighbour" % (trials, changed))


def probe_af_redissolve_absorption_iteration() -> None:
    # Cell path: big fluvial cell then alternating small cells (threshold 3).
    cell_adj = {i: [j for j in (i - 1, i + 1) if 0 <= j < 5] for i in range(5)}
    cell_area = [Fr(10), Fr(1), Fr(1), Fr(1), Fr(1)]
    lab = [F, P, F, P, F]
    p1 = redissolve_pass(cell_adj, cell_area, Fr(3), lab, "absorb")
    p2 = redissolve_pass(cell_adj, cell_area, Fr(3), p1, "absorb")
    p3 = redissolve_pass(cell_adj, cell_area, Fr(3), p2, "absorb")
    single_pass_not_idem = p1 != p2
    converged = p2 == p3
    rng = random.Random(29)
    max_passes, ok_conv = 0, True
    for _ in range(200):
        n = rng.randint(2, 25)
        adj = random_graph(rng, n, 0.1)
        areas = [Fr(rng.randint(1, 6)) for _ in range(n)]
        L = [rng.choice((F, P)) for _ in range(n)]
        for passes in range(1, n + 2):
            nxt = redissolve_pass(adj, areas, Fr(4), L, "absorb")
            if nxt == L:
                break
            L = nxt
        else:
            ok_conv = False
        max_passes = max(max_passes, passes)
    ok = single_pass_not_idem and converged and ok_conv
    record("probe_af_redissolve_absorption_iteration", ok,
           "re-dissolved single pass NOT idempotent (FPFPF -> %s -> %s); iterated passes reach a fixed point (max %d passes on 200 meshes)"
           % ("".join(x[0].upper() for x in p1), "".join(x[0].upper() for x in p2), max_passes))


def probe_af_ambiguous_exempt() -> None:
    area, A_min = [Fr(1), Fr(1), Fr(9)], Fr(2)
    lab = [A, U, F]
    g = [[1, 2], [0, 2], [0, 1]]
    ok = flip_components(area, A_min, lab) == lab and absorb_components(g, area, A_min, lab) == lab
    record("probe_af_ambiguous_exempt", ok, "sub-threshold ambiguous / unclassified components unchanged by flip and absorption")


# ---------------------------------------------------------------- arrival time (Family 3)

def bump(t0: Fr, t: Fr) -> Fr:
    return max(Fr(0), 1 - abs(t - t0))


def classify(tau, tpk):
    return F if tau < tpk else P


def phys_label(dF, dP, tpk):
    return F if dP(tpk) < dF(tpk) else P


GRID = [Fr(k, 4) for k in range(-8, 97)]  # -2 h .. 24 h in quarter hours


def peak_time(h):
    best = max(h(t) for t in GRID)
    return next(t for t in GRID if h(t) == best)


def probe_at_separated_regime_exact() -> None:
    rng = random.Random(31)
    tau = Fr(6)
    ok, n = True, 0
    for _ in range(300):
        if rng.random() < 0.5:   # pluvial pond, fully receded by tau
            t0 = Fr(rng.randint(0, 16), 4)
            amp = Fr(rng.randint(1, 9), 3)
            dF = lambda t: Fr(0)
            dP = (lambda t0, amp: (lambda t: amp * bump(t0, t)))(t0, amp)
        else:                    # fluvial wave arriving after tau
            t0 = Fr(rng.randint(29, 88), 4)
            amp = Fr(rng.randint(1, 9), 3)
            dF = (lambda t0, amp: (lambda t: amp * bump(t0, t)))(t0, amp)
            dP = lambda t: Fr(0)
        sep = all(dF(t) == 0 for t in GRID if t <= tau) and all(dP(t) == 0 for t in GRID if t > tau)
        tpk = peak_time(lambda t: dF(t) + dP(t))
        ok &= sep and dF(tpk) + dP(tpk) > 0 and classify(tau, tpk) == phys_label(dF, dP, tpk)
        n += 1
    record("probe_at_separated_regime_exact", ok,
           "%d separated-regime cells (exact Fractions, tau = 6 h): classifier = physical label in every cell (AT.2)" % n)


def probe_at_pairwise_delta_t_vs_threshold() -> None:
    # Two-zone strip: pluvial cells peak at 1-2 h, fluvial cells at 20-21 h.
    n = 20
    adj = {i: [j for j in (i - 1, i + 1) if 0 <= j < n] for i in range(n)}
    times = [1 + (i % 2) for i in range(10)] + [20 + (i % 2) for i in range(10)]
    seeds = seed_reference(boundary_pairs(adj, times, 12), times)
    grown, _, _ = grow_python(adj, times, 2, [seeds.get(c, U) for c in range(n)])
    thresh = [classify(12, t) for t in times]
    agree_two_zone = finalize(grown) == thresh
    # Gradual 1 h/cell gradient: no adjacent pair differs by delta_t, so pairwise seeding finds
    # nothing while a single threshold still splits the strip.
    times_g = list(range(n))
    seeds_g = seed_reference(boundary_pairs(adj, times_g, 12), times_g)
    grown_g, _, _ = grow_python(adj, times_g, 2, [seeds_g.get(c, U) for c in range(n)])
    diverge = finalize(grown_g) == [A] * n and len(set(classify(Fr(19, 2), t) for t in times_g)) == 2
    ok = agree_two_zone and diverge
    record("probe_at_pairwise_delta_t_vs_threshold", ok,
           "two-zone strip: pairwise delta_t=12 h growth = threshold rule; 1 h/cell gradient: pairwise seeding finds no seed (all ambiguous) while a threshold splits it")


def min_errors(phys, tpk):
    cands = sorted(set(tpk))
    taus = [cands[0] - 1] + cands + [cands[-1] + 1]
    return min(sum(classify(tau, t) != p for t, p in zip(tpk, phys)) for tau in taus)


def probe_c5_timing_inversion_counterexample() -> None:
    # Lean AT.14 witness: cell 0 slow pluvial depression bump(2), cell 1 fast tributary bump(1).
    dF = [lambda t: Fr(0), lambda t: bump(Fr(1), t)]
    dP = [lambda t: bump(Fr(2), t), lambda t: Fr(0)]
    tpk = [peak_time(lambda t, c=c: dF[c](t) + dP[c](t)) for c in range(2)]
    phys = [phys_label(dF[c], dP[c], tpk[c]) for c in range(2)]
    sweep = [Fr(k, 100) for k in range(-500, 1001)]
    errs = [sum(classify(tau, tpk[c]) != phys[c] for c in range(2)) for tau in sweep]
    slow = classify(Fr(1), Fr(2)) == F and phys_label(lambda t: Fr(0), lambda t: bump(Fr(2), t), Fr(2)) == P
    fast = classify(Fr(1), Fr(1, 2)) == P and phys_label(lambda t: bump(Fr(1, 2), t), lambda t: Fr(0), Fr(1, 2)) == F
    ok = tpk == [2, 1] and phys == [P, F] and min(errs) == 1 and slow and fast
    record("probe_c5_timing_inversion_counterexample", ok,
           "C5: peaks %s, physical %s; %d thresholds in [-5, 10] h all misclassify >= %d cell (AT.12-AT.14)"
           % ([str(t) for t in tpk], phys, len(sweep), min(errs)))


def probe_at_threshold_sweep_error_floor() -> None:
    rng = random.Random(37)
    ok, inverted, separable = True, 0, 0
    for _ in range(500):
        n = rng.randint(2, 12)
        phys = [rng.choice((F, P)) for _ in range(n)]
        tpk = [Fr(rng.randint(0, 48), 2) for _ in range(n)]
        sep = all(tpk[a] < tpk[b] for a in range(n) for b in range(n) if phys[a] == P and phys[b] == F)
        m = min_errors(phys, tpk)
        ok &= (m == 0) == sep
        if not sep:
            inverted += 1
            ok &= m >= 1
        else:
            separable += 1
    record("probe_at_threshold_sweep_error_floor", ok,
           "500 random fields: error-free threshold exists iff pluvial peaks precede fluvial peaks (AT.8); %d inverted fields all have error floor >= 1, %d separable fields reach 0" % (inverted, separable))


def main() -> int:
    probes = [
        probe_pf_join_semilattice_exact,
        probe_pf_queue_order_permutation_sweep,
        probe_pf_python_vs_queue_equivalence,
        probe_pf_seed_pair_order_invariance,
        probe_pf_partition_completeness,
        probe_pf_fcfs_order_dependence_falsifier,
        probe_pf_priority_key_tiebreak,
        probe_af_flip_oscillation_c4,
        probe_af_absorb_idempotency_random,
        probe_af_redissolve_absorption_iteration,
        probe_af_ambiguous_exempt,
        probe_at_separated_regime_exact,
        probe_at_pairwise_delta_t_vs_threshold,
        probe_c5_timing_inversion_counterexample,
        probe_at_threshold_sweep_error_floor,
    ]
    for p in probes:
        try:
            p()
        except Exception as exc:  # a crashing probe is a failing probe
            record(p.__name__, False, "exception: %r" % (exc,))
    failed = [name for name, ok, _ in RESULTS if not ok]
    print("\n%d/%d standalone L1 model probes PASS (not compiled-engine L2)" % (len(RESULTS) - len(failed), len(RESULTS)))
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
