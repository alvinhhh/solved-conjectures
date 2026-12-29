#!/usr/bin/env python3
"""Exact, bounded checks for the hidden-permutation matching distribution."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, permutations
import math
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rejects(function, message):
    try:
        function()
    except ValueError:
        return
    raise ValueError("negative control was accepted: " + message)


def recurrence(d, layers):
    u = [Q(1)]
    for _ in range(layers):
        u.append(u[-1] - (1 - (1 - u[-1]) ** d) / d)
    a = Q(d - 1, d)
    return u, 1 - sum(a ** k * u[k + 1] / d for k in range(layers))


def layout(d, layers):
    groups = []
    for j in range(layers):
        ranges = [range(d - 1 if k < j else d)
                  for k in range(layers) if k != j]
        for rest in product(*ranges):
            group = []
            for value in range(d):
                slot = list(rest)
                slot.insert(j, value)
                group.append(tuple(slot))
            groups.append((j, tuple(group)))
    return groups


def inputs(d, layers, shuffled=True):
    """Enumerate labels, retaining every permutation before the last layer.

    In the last layer only retirement matters for all tested rewards: every
    remaining arrival is a singleton. Canonicalizing the surviving order
    removes a constant factor ((d-1)!) per last-layer group.
    """
    groups = layout(d, layers)
    full = tuple(permutations(range(d)))
    retirement = tuple(tuple(i for i in range(d) if i != r) + (r,)
                       for r in range(d))
    choices = [(full if j < layers - 1 else retirement)
               if shuffled else (tuple(range(d)),) for j, _ in groups]
    for orders in product(*choices):
        grid = {slot: label for label, slot in
                enumerate(product(range(d), repeat=layers))}
        neighborhoods, retired, phases = [], [], []
        for (j, slots), order in zip(groups, orders):
            labels = tuple(grid[s] for s in slots)
            neighborhoods.append(labels)
            phases.append(j)
            outgoing = tuple(labels[i] for i in order)
            for slot, label in zip(slots, outgoing):
                grid[slot] = label
            retired.append(grid.pop(slots[-1]))
        for slot in sorted(grid):
            neighborhoods.append((grid[slot],))
            retired.append(grid[slot])
            phases.append(layers)
        yield tuple(neighborhoods), tuple(retired), tuple(phases)


def optimum(graph):
    """Independent augmenting-path maximum cardinality matching."""
    owner = {}

    def augment(arrival, seen):
        for label in graph[arrival]:
            if label in seen:
                continue
            seen.add(label)
            if label not in owner or augment(owner[label], seen):
                owner[label] = arrival
                return True
        return False

    return sum(augment(i, set()) for i in range(len(graph)))


def feasible_input(d, layers, graph, retired):
    n = d ** layers
    check(len(graph) == n, "arrival count")
    check(sorted(retired) == list(range(n)), "retirement witness")
    degrees = Counter()
    for neighbors, witness in zip(graph, retired):
        check(1 <= len(neighbors) <= d, "online degree")
        check(len(set(neighbors)) == len(neighbors), "duplicate neighbor")
        check(witness in neighbors, "witness is not adjacent")
        degrees.update(neighbors)
    check(set(degrees) == set(range(n)), "offline labels")
    check(max(degrees.values()) <= layers + 1, "offline degree")
    check(optimum(graph) == n, "offline optimum")


def validate_choice(neighbors, used, choice):
    check(choice is None or (choice in neighbors and choice not in used),
          "illegal matching action")


def policy(name, free, history, index, internal):
    if not free or name == "skip_all":
        return None
    if name == "skip_first" and index == 0:
        return None
    # Skip the first internal arrival in the final layer. All subsequent
    # decisions are greedy, so terminal-order canonicalization is harmless.
    if name == "skip_last_layer" and index == internal:
        return None
    if name == "max":
        return max(free)
    if name == "history":
        return max(free) if (sum(history) + len(history)) % 2 else min(free)
    return min(free)


def play(name, graph, retired, phases, layers, masks=None, losses=None):
    used, history = set(), []
    internal = next(i for i, phase in enumerate(phases) if phase == layers - 1)
    for i, (neighbors, witness, phase) in enumerate(zip(graph, retired, phases)):
        free = sorted(set(neighbors) - used)  # Neighborhoods reveal no slot order.
        if masks is not None and phase < layers:
            mask = sum(1 << k for k, label in enumerate(neighbors) if label not in used)
            masks[i][mask] += 1
        choice = policy(name, free, history, i, internal)
        validate_choice(neighbors, used, choice)
        if name in ("min", "max", "history"):
            check((choice is not None) == bool(free), "greedy action missing")
        if choice is not None:
            used.add(choice)
            history.append(choice)
        if losses is not None and phase < layers:
            losses[phase] += witness not in used
    return len(used)


def coupled_greedy(graph):
    virtual, real = set(), set()
    for i, neighbors in enumerate(graph):
        free = set(neighbors) - virtual
        choice = min(free) if free and i != 0 else None
        validate_choice(neighbors, virtual, choice)
        if choice is not None:
            virtual.add(choice)
        real_free = set(neighbors) - real
        taken = choice if choice is not None and choice in real_free else (
            min(real_free) if real_free else None)
        validate_choice(neighbors, real, taken)
        if taken is not None:
            real.add(taken)
        check(virtual <= real, "greedification prefix inclusion")
    return len(virtual), len(real)


def local_dominance():
    count = 0
    for d in range(2, 6):
        neighbors = set(range(d))
        for state in product(range(3), repeat=d):
            virtual = {i for i, value in enumerate(state) if value == 2}
            real = {i for i, value in enumerate(state) if value >= 1}
            for choice in [None] + sorted(neighbors - virtual):
                next_virtual = virtual | ({choice} if choice is not None else set())
                free = neighbors - real
                actions = [choice] if choice in free else (sorted(free) or [None])
                for taken in actions:
                    next_real = real | ({taken} if taken is not None else set())
                    check(next_virtual <= next_real, "local dominance")
                    count += 1
    return count


def enumerate_case(d, layers, fault):
    names = ("min", "max", "history", "skip_first", "skip_last_layer", "skip_all")
    totals = Counter()
    reward_laws = {name: Counter() for name in names[:3]}
    masks = {name: defaultdict(Counter) for name in names[:3]}
    losses = {name: Counter() for name in names[:3]}
    u, ratio = recurrence(d, layers)
    count = 0
    coupled_total = 0
    for graph, retired, phases in inputs(d, layers):
        feasible_input(d, layers, graph, retired)
        for name in names:
            reward = play(name, graph, retired, phases, layers,
                          masks.get(name), losses.get(name))
            totals[name] += reward
            if name in reward_laws:
                reward_laws[name][reward] += 1
        virtual, real = coupled_greedy(graph)
        check(virtual == play("skip_first", graph, retired, phases, layers),
              "virtual policy changed")
        coupled_total += real
        count += 1
    expected_count = math.factorial(d) ** sum(
        (d - 1) ** j * d ** (layers - j - 1) for j in range(layers - 1))
    expected_count *= d ** ((d - 1) ** (layers - 1))
    check(count == expected_count, "enumeration count")
    expected = d ** layers * ratio + (Q(1, 1000) if fault == "recurrence" else 0)
    for name in names[:3]:
        check(Q(totals[name], count) == expected, "recurrence reward: " + name)
        check(reward_laws[name] == reward_laws["min"], "greedy reward law")
        for i, (phase, _) in enumerate(layout(d, layers)):
            for mask in range(1 << d):
                free = mask.bit_count()
                probability = u[phase] ** free * (1 - u[phase]) ** (d - free)
                check(Q(masks[name][i][mask], count) == probability,
                      "within-group independence: " + name)
        for phase in range(layers):
            groups = (d - 1) ** phase * d ** (layers - phase - 1)
            check(Q(losses[name][phase], count) == groups * u[phase + 1],
                  "retired free probability")
    check(Q(coupled_total, count) == expected, "coupled greedy mean")
    for name in ("skip_first", "skip_last_layer"):
        check(totals[name] < totals["min"], "skipping must lose in expectation")
    check(totals["skip_all"] == 0, "skip-all reward")
    means = {name: str(Q(totals[name], count)) for name in names}
    print("d=%d L=%d inputs=%d ratio=%s means=%s" % (d, layers, count, ratio, means))
    return ratio


def bounded_recurrence(d, bits=96):
    """Outward-rounded rational intervals; intermediate size is O(bits*d)."""
    scale = 1 << bits
    low = high = Q(1)
    a = Q(d - 1, d)
    rlow = rhigh = Q(1)
    widest = 0
    for k in range(d):
        tlow = low - (1 - (1 - low) ** d) / d
        thigh = high - (1 - (1 - high) ** d) / d
        low = Q((tlow.numerator * scale) // tlow.denominator, scale)
        high = Q(-((-thigh.numerator * scale) // thigh.denominator), scale)
        check(0 <= low <= high <= 1, "recurrence interval")
        widest = max(widest, low.denominator.bit_length(), high.denominator.bit_length())
        rlow -= a ** k * high / d
        rhigh -= a ** k * low / d
    return low, high, rlow, rhigh, widest


def recurrence_bounds():
    for d in range(2, 33):
        lo, hi, rlo, rhi, width = bounded_recurrence(d)
        a = Q(d - 1, d)
        bound = 1 - a ** d - a ** (2 * d - 1) / d ** 2
        check(rhi <= bound, "explicit R_d bound d=%d" % d)
        check(lo >= a ** d / d, "last iterate lower bound")
        check(width <= 97, "unbounded stored recurrence denominator")
        if d <= 5:
            exact_u, exact_r = recurrence(d, d)
            check(lo <= exact_u[-1] <= hi and rlo <= exact_r <= rhi,
                  "interval misses exact recurrence")
            for k in range(d + 1):
                check(exact_u[k] >= 1 - Q(k, d), "linear lower estimate")
            for k in range(d):
                prefix = recurrence(d, k)[1]
                check(0 <= prefix - exact_r <= a ** k, "finite tail bound")
    print("recurrence bounds: d=2..32, 96-bit outward intervals; exact cross-check d=2..5")


def taylor(n, x):
    term = result = Q(1)
    for i in range(1, n + 1):
        term = -term * x / i
        result += term
    return result


def limit_certificate():
    """Check the finite and two-sided enclosures in LIMIT.md."""
    scale = 10**6
    base = Q(367879, scale)
    check(base < taylor(9, Q(1)), "Taylor bound at one")
    z = Q(0)
    steps = []
    for h in range(-10, 3):
        z = z - int(h > 0) + base ** max(1 - h, 0) * taylor(7, z)
        steps.append(math.floor(scale * z))
        z = Q(steps[-1], scale)
        check(0 <= z <= 1, "lower iteration leaves unit interval")
    check(steps == [16, 61, 184, 519, 1430, 3905, 10616, 28738, 77114,
                    202404, 502874, 107663, 5593], "lower iteration")
    check(base * Q(sum(steps), scale) == Q(346217180843, 10**12),
          "sum of thirteen terms")
    unit = 10**16
    lo, hi = taylor(15, Q(1)), taylor(16, Q(1))
    check(0 < lo < hi < 1, "invalid exponential enclosure")
    x, y = Q(0), hi**34 / (1 - hi)
    left, right = Q(0), y / (1 - hi)
    for h in range(-32, 6):
        r = max(1 - h, 0)
        c = int(h > 0)
        x = max(Q(0), Q(math.floor(unit * (x - c + lo**r * taylor(15, x))), unit))
        y = Q(math.ceil(unit * (y - c + hi**r * taylor(16, y))), unit)
        check(0 <= x <= y <= 1, "invalid iteration enclosure")
        left += x
        right += y
    check(Q(346278469404, 10**12) < lo * left <= hi * (right + y*y)
          < Q(346278469406, 10**12), "coefficient enclosure")
    print("coefficient certificate: 0.346278469404 < kappa < 0.346278469406")


def negative_controls(fault):
    rejects(lambda: validate_choice((0, 1), set(), 2), "non-neighbor")
    rejects(lambda: validate_choice((0, 1), {0}, 0), "reused label")
    graph, retired, phases = next(inputs(3, 2))
    bad = (retired[1],) + retired[1:]
    rejects(lambda: feasible_input(3, 2, graph, bad), "repeated retirement")
    graph, retired, phases = next(inputs(3, 2, shuffled=False))
    low = play("min", graph, retired, phases, 2)
    high = play("max", graph, retired, phases, 2)
    check((low, high) == (5, 9), "no-shuffle control")
    check(len(set(retired)) == 9 and all(r in g for r, g in zip(retired, graph)),
          "clairvoyant retirement matching")
    # Two surviving slots from one first-layer group are dependent.
    pair_free = Q(sum(all(label != 0 for label in order[:2])
                      for order in permutations(range(3))), 6)
    check(pair_free == Q(1, 3) and pair_free != Q(2, 3) ** 2,
          "false independence across groups was not detected")
    check(policy("history", [0, 1], [], 0, 0) !=
          policy("history", [0, 1], [0], 1, 0), "history policy is local")
    if fault == "policy":
        validate_choice((0, 1), {0}, 0)
    if fault == "graph":
        feasible_input(3, 2, graph, bad)
    print("negative controls: illegal actions, invalid witness, omitted shuffle, leaked retirement, false independence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inject-fault", choices=("recurrence", "policy", "graph"))
    args = parser.parse_args()
    try:
        negative_controls(args.inject_fault)
        print("local dominance transitions:", local_dominance())
        check(enumerate_case(3, 2, args.inject_fault) == Q(511, 729), "nine-arrival ratio")
        enumerate_case(2, 2, args.inject_fault)
        enumerate_case(2, 3, args.inject_fault)
        recurrence_bounds()
        limit_certificate()
        print("All finite matching checks passed.")
        return 0
    except ValueError as error:
        print("FAIL: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
