#!/usr/bin/env python3
"""Standalone L1 model probes for every HEC-HMS Spec ledger row.

Uses only integers and Fraction for hydrologic data and calculations.
Compiled-engine L2: Pending.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def coefficients(k, x, dt, n):
    ks = k / n
    denominator = 2 * ks * (1 - x) + dt
    return (
        (dt - 2 * ks * x) / denominator,
        (dt + 2 * ks * x) / denominator,
        (2 * ks * (1 - x) - dt) / denominator,
    )


def feasible_bounds(k, x, dt):
    return max(1, ceil(2 * k * x / dt)), min(100, floor(2 * k * (1 - x) / dt))


def probe_mk_coefficients():
    for k, x, dt, n in product(
        (F(1, 10**9), F(1), F(2), F(1000)),
        (F(0), F(1, 5), F(1, 2)),
        (F(1, 10**9), F(1, 12), F(2)),
        (1, 5, 10, 100),
    ):
        c0, c1, c2 = coefficients(k, x, dt, n)
        assert sum((c0, c1, c2)) == 1 and c1 > 0
        assert (c0 >= 0) == (2 * k * x <= n * dt)
        assert (c2 >= 0) == (n * dt <= 2 * k * (1 - x))
    assert coefficients(F(4), F(1, 2), F(1), 4) == (0, 1, 0)


def probe_mk_feasibility():
    cases = (
        (F(1), F(1, 5), F(1, 12), (5, 19)),
        (F(2), F(1, 5), F(1, 12), (10, 38)),
        (F(250), F(1, 5), F(1), (100, 100)),
        (F(25001, 100), F(1, 5), F(1), (101, 100)),
        (F(3, 2), F(1, 2), F(1), (2, 1)),
        (F(1), F(0), F(3), (1, 0)),
    )
    for k, x, dt, expected in cases:
        lower, upper = feasible_bounds(k, x, dt)
        assert (lower, upper) == expected
        brute = [n for n in range(1, 101) if 2 * k * x <= n * dt <= 2 * k * (1 - x)]
        assert brute == list(range(lower, upper + 1))
        target = min(100, max(1, round(k / dt)))
        selected = min(upper, max(lower, target)) if brute else target
        assert 1 <= selected <= 100
        assert all(c >= 0 for c in coefficients(k, x, dt, selected)) == bool(brute)


def route(weights, inflow, initial):
    out = [initial]
    for old, new in zip(inflow, inflow[1:]):
        out.append(sum(c * q for c, q in zip(weights, (new, old, out[-1]))))
    return out


def probe_mk_startup():
    k, x, dt = F(2), F(1, 5), F(1, 12)
    inflow = [0, 1, 0, 10**6, 10**6, 0, 0]
    old = coefficients(k, x, dt, 5)
    assert old[0] == route(old, inflow, 0)[1] == F(-23, 217)
    for n in range(10, 39):
        out = route(coefficients(k, x, dt, n), inflow, 0)
        for t, (old_in, new_in) in enumerate(zip(inflow, inflow[1:])):
            assert 0 <= min(old_in, new_in, out[t]) <= out[t + 1] <= max(old_in, new_in, out[t])
    assert route(coefficients(k, x, dt, 10), inflow, 0)[1] == F(1, 121)


def route_cascade(weights, inflow, initial, subreaches):
    series = list(inflow)
    for _ in range(subreaches):
        series = route(weights, series, initial)
    return series


def probe_mk_cascade():
    # Single-subreach vs. N-subreach cascade boundary checks (Audit 43 M2):
    # 1. Legacy N=5 at K=2 hr, X=0.2, dt=5 min: 1-subreach O1 = -23/217,
    #    5-subreach cascade O1 = (-23/217)^5 (still negative, distinct magnitude).
    k, x, dt = F(2), F(1, 5), F(1, 12)
    step_in = [0, 1, 0, 0]
    w5 = coefficients(k, x, dt, 5)
    assert route(w5, step_in, 0)[1] == F(-23, 217)
    assert route_cascade(w5, step_in, 0, 5)[1] == F(-23, 217) ** 5

    # 2. Infeasible N=6 (C0 = -3/37 < 0): 1st subreach goes negative at t=1,
    #    yet 6-subreach cascade O1 = (-3/37)^6 = 729 / 2565726409 > 0.
    w6 = coefficients(k, x, dt, 6)
    assert w6[0] == F(-3, 37)
    assert route_cascade(w6, step_in, 0, 6)[1] == F(729, 2565726409) > 0

    # 3. Feasible N=2 at K=2, X=1/2, dt=1 with pulse [0, 10, 0, 0]:
    #    pure-delay cascade outputs O3^(2) = 10 > max(I3, I2, O2^(2)) = 0,
    #    showing MK.13's local one-step upper bound is strictly per-subreach
    #    while global non-negativity is preserved across every feasible cascade.
    w2 = coefficients(F(2), F(1, 2), F(1), 2)
    assert w2 == (0, 1, 0)
    pulse = [0, 10, 0, 0]
    casc2 = route_cascade(w2, pulse, 0, 2)
    assert casc2 == [0, 0, 0, 10]
    assert casc2[3] > max(pulse[3], pulse[2], casc2[2])
    for n in range(10, 39):
        out_n = route_cascade(coefficients(k, x, dt, n), [0, 1, 0, 10, 0], 0, n)
        assert all(q >= 0 for q in out_n)


def convolution(rain, uh):
    if not rain or not uh:
        return []
    return [
        sum(rain[j] * uh[k - j] for j in range(len(rain)) if 0 <= k - j < len(uh))
        for k in range(len(rain) + len(uh) - 1)
    ]


def probe_uh_convolution():
    for rain, uh in product(
        ([0, 4, 0, 2], [1, 2], [0], []),
        ([F(1, 3), F(2, 3)], [F(1, 10**9), 0, 2], [0], []),
    ):
        out = convolution(rain, uh)
        assert sum(out) == sum(rain) * sum(uh)
        bigger = convolution([p + 1 for p in rain], uh)
        assert all(0 <= q <= r for q, r in zip(out, bigger))
    assert convolution([1, 2], [F(1, 3), F(2, 3)]) == [F(1, 3), F(4, 3), F(4, 3)]


def probe_uh_tail():
    rain = [0, 0, 3]
    uh = [F(1, 3), 0, F(2, 3)]
    full = convolution(rain, uh)
    assert full == [0, 0, 1, 0, 2]
    assert sum(full[:len(rain)]) == 1 < sum(full) == sum(rain) == 3


def probe_uh_sampling():
    for dt, lag in product((F(1, 10**9), F(2), F(5), F(20), F(29)), (F(5), F(7), F(70), F(100))):
        peak = dt / 2 + lag
        ready = dt <= F(2, 7) * lag
        assert ready == (peak >= 4 * dt) == (peak / dt >= 4)
    assert F(2) / 2 + 7 == 4 * 2
    assert (F(5) / 2 + 5) / 5 == F(3, 2) < 4
    assert F(2, 7) < F(29, 100) and (F(29) / 2 + 100) / 29 < 4


def recursive_area(children, areas, node):
    return areas[node] + sum(recursive_area(children, areas, child) for child in children[node])


def upstream_set(children, node):
    found = {node}
    pending = list(children[node])
    while pending:
        child = pending.pop()
        if child not in found:
            found.add(child)
            pending.extend(children[child])
    return found


def probe_wa_tree():
    parent = (2, 2, 4, 4, 4)
    children = [tuple(u for u, p in enumerate(parent) if p == v and u != v) for v in range(5)]
    for areas in ([1, F(1, 10**9), 1000, 2, 3], [0, 0, 0, 0, 0]):
        cda = [recursive_area(children, areas, v) for v in range(5)]
        assert cda == [sum(areas[u] for u in upstream_set(children, v)) for v in range(5)]
        assert cda[-1] == sum(areas)
        for u, p in enumerate(parent[:-1]):
            assert cda[p] >= cda[u]
            if areas[p] > 0:
                assert cda[p] - cda[u] >= areas[p]


def probe_wa_diamond():
    children = ((), (0,), (0,), (1, 2))
    for areas in ([1, 1, 1, 1], [F(1, 10**9), 2, 3, 4], [0, 2, 3, 4]):
        reachable = upstream_set(children, 3)
        deduplicated = sum(areas[u] for u in reachable)
        naive = recursive_area(children, areas, 3)
        assert reachable == {0, 1, 2, 3}
        assert naive - deduplicated == areas[0]
    assert recursive_area(children, [1] * 4, 3) == 5


def admitted_dar(knots):
    return (
        bool(knots)
        and knots[0][0] > 0
        and all(0 < y <= 1 for _, y in knots)
        and all(a < b and fa >= fb for (a, fa), (b, fb) in zip(knots, knots[1:]))
    )


def ramp_arf(knots, area):
    anchored = [(F(0), F(1)), *knots]
    return 1 - sum(
        (fa - fb) * min(1, max(0, (area - a) / (b - a)))
        for (a, fa), (b, fb) in zip(anchored, anchored[1:])
    )


def segment_arf(knots, area):
    if area <= 0:
        return F(1)
    a, fa = F(0), F(1)
    for b, fb in knots:
        if area <= b:
            return ((b - area) * fa + (area - a) * fb) / (b - a)
        a, fa = b, fb
    return fa


def probe_wa_arf_segments():
    for knots in (
        [(F(1, 10**9), F(1, 2))],
        [(F(2), F(3, 4)), (F(3), F(3, 4)), (F(7), F(1, 3))],
    ):
        grid = {F(n, 8) for n in range(-8, 65)}
        grid.update(x for x, _ in knots)
        grid.update((a + b) / 2 for (a, _), (b, _) in zip([(F(0), F(1)), *knots], knots))
        values = [ramp_arf(knots, x) for x in sorted(grid)]
        assert values == [segment_arf(knots, x) for x in sorted(grid)]
        assert values == sorted(values, reverse=True)
        assert all(knots[-1][1] <= value <= 1 for value in values)
        assert all(ramp_arf(knots, x) == y for x, y in knots)


def dar_lookup_with_guards(knots, area):
    """Exact-Fraction reference for HmsArf.lookup_arf_from_dar skipped branches."""
    if not knots:
        return F(1)
    ordered = sorted(knots, key=lambda pair: pair[0])
    # Deduplicate equal areas by keeping the last entry after sorting (guarding 0-width spans)
    dedup = {}
    for a, f in ordered:
        dedup[a] = f
    clean = sorted(dedup.items(), key=lambda pair: pair[0])
    if clean[0][0] > 0:
        clean = [(F(0), F(1)), *clean]
    if area <= clean[0][0]:
        val = clean[0][1]
    elif area >= clean[-1][0]:
        val = clean[-1][1]
    else:
        val = clean[-1][1]
        for (a, fa), (b, fb) in zip(clean, clean[1:]):
            if area <= b:
                val = ((b - area) * fa + (area - a) * fb) / (b - a)
                break
    return min(F(1), max(F(0), val))


def probe_wa_arf_domain():
    # Exercises actual skipped-branch behavior rather than only checking admitted_dar:
    assert admitted_dar([(F(1), F(1)), (F(2), F(1))])
    # 1. Empty table -> identity fallback 1.0
    assert not admitted_dar([])
    assert dar_lookup_with_guards([], F(5)) == F(1)
    # 2. Existing zero knot -> avoids duplicate (0, 1) zero-width segment (where Lean uses x/0 = 0)
    zero_knot = [(F(0), F(1)), (F(10), F(9, 10))]
    assert not admitted_dar(zero_knot)
    assert dar_lookup_with_guards(zero_knot, F(5)) == F(19, 20)
    assert dar_lookup_with_guards(zero_knot, F(5)) == ramp_arf([(F(10), F(9, 10))], F(5))
    # 3. Duplicate knots -> zero-width span avoided via deduplication
    dup_knots = [(F(1), F(1)), (F(1), F(1, 2))]
    assert not admitted_dar(dup_knots)
    assert dar_lookup_with_guards(dup_knots, F(1)) == F(1, 2)
    # 4. Unsorted knots -> sorting recovers exact admitted ramp_arf values
    unsorted = [(F(2), F(1, 2)), (F(1), F(3, 4))]
    assert not admitted_dar(unsorted)
    assert dar_lookup_with_guards(unsorted, F(3, 2)) == ramp_arf(sorted(unsorted), F(3, 2)) == F(5, 8)
    # 5. Out-of-range factors -> clipped to [0, 1]
    assert not admitted_dar([(F(1), F(0))]) and dar_lookup_with_guards([(F(1), F(0))], F(1)) == F(0)
    assert not admitted_dar([(F(1), F(3, 2))]) and dar_lookup_with_guards([(F(1), F(3, 2))], F(1)) == F(1)
    # 6. Non-antitone curve -> violates monotonicity outside AdmittedDar
    non_antitone = [(F(1), F(1, 2)), (F(2), F(3, 4))]
    assert not admitted_dar(non_antitone)
    assert dar_lookup_with_guards(non_antitone, F(2)) > dar_lookup_with_guards(non_antitone, F(1))


def probe_wa_arf_transition():
    knots = [(F(2), F(3, 4)), (F(4), F(1, 2))]
    first, factor = knots[0]
    assert 1 - factor == F(1, 4)
    assert ramp_arf(knots, F(-1)) == ramp_arf(knots, F(0)) == 1
    assert ramp_arf(knots, first) == factor and ramp_arf(knots, F(10**6)) == F(1, 2)
    for eps in (F(1), F(1, 100), F(1, 10**9)):
        left, right = first - eps, first + eps
        legacy_left = 1 if left < first else segment_arf(knots, left)
        legacy_right = 1 if right <= first else segment_arf(knots, right)
        assert legacy_left - factor == F(1, 4)
        assert 1 - legacy_right == F(1, 4) + eps / 8
        assert ramp_arf(knots, left) - factor == factor - ramp_arf(knots, right) == eps / 8


def main():
    probes = (
        probe_mk_coefficients, probe_mk_feasibility, probe_mk_startup, probe_mk_cascade,
        probe_uh_convolution, probe_uh_tail, probe_uh_sampling,
        probe_wa_tree, probe_wa_diamond, probe_wa_arf_segments, probe_wa_arf_domain, probe_wa_arf_transition,
    )
    passed = 0
    for probe in probes:
        try:
            probe()
        except Exception as error:
            print(f"FAIL {probe.__name__} ({error!r})")
        else:
            passed += 1
            print(f"PASS {probe.__name__}")
    print(f"{passed}/{len(probes)} standalone L1 model probes PASS")
    print("Compiled-engine L2: Pending")
    return int(passed != len(probes))


if __name__ == "__main__":
    raise SystemExit(main())
