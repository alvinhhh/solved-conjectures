"""Small exact tests for configuration width. Standard library only."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def check(value, why):
    if not value:
        raise ArithmeticError(why)


def precedes(a, b, i):
    # The i-th increment is largest. In a complete tie use potential zero.
    delta = [v-u for u, v in zip(a, b)]
    return delta[i] == max(delta) and (min(delta) < max(delta) or delta[0] >= 0)


def graph_instance(n, edges, paths, pad=0):
    """Convert a shortest-path cover into chain lists on distinct copies."""
    dist = [[n]*n for _ in range(n)]
    for v in range(n):
        dist[v][v] = 0
    for v, w in edges:
        dist[v][w] = dist[w][v] = 1
    for t, v, w in product(range(n), repeat=3):
        dist[v][w] = min(dist[v][w], dist[v][t] + dist[t][w])
    covered = set()
    copies, chains = [], []
    for path in paths:
        check(path and dist[path[0]][path[-1]] == len(path)-1, "not shortest")
        covered.update(tuple(sorted(e)) for e in zip(path, path[1:]))
        chains.append(list(range(len(copies), len(copies) + len(path))))
        copies.extend(path)
    check(covered == set(edges) and set(copies) == set(range(n)), "not a cover")
    pi = [tuple(dist[path[0]][v] for path in paths) + (0,)*pad for v in copies]
    return chains + [[] for _ in range(pad)], pi, copies


def compile_demands(chains, pi, stats):
    """Each demand is a family of sufficient masks. All demands must be met."""
    check(sorted(v for chain in chains for v in chain) == list(range(len(pi))), "partition")
    rules = [[] for _ in pi]
    for i, chain in enumerate(chains):
        for u, v in combinations(chain, 2):
            check(pi[u] != pi[v] and precedes(pi[u], pi[v], i), "chain order")
        for u, v in zip(chain, chain[1:]):
            rules[u].append((1 << v,))
            rules[v].append((1 << u,))
        for v in range(len(pi)):
            if v in chain:
                continue
            lo = max((j for j, u in enumerate(chain) if precedes(pi[u], pi[v], i)), default=-1)
            hi = next((j for j, u in enumerate(chain) if precedes(pi[v], pi[u], i)), len(chain))
            if lo < 0 or hi == len(chain):
                continue
            check(lo <= hi, "reversed bounds")
            if lo == hi:
                check(pi[chain[lo]] == pi[v], "false tie")
                stats["ties"] += 1
                rules[v].append((1 << chain[lo],))
            else:
                stats["intervals"] += 1
                stats["alternatives"] += hi-lo > 1
                rules[v].append(tuple((1 << chain[j]) | (1 << chain[j+1]) for j in range(lo, hi)))
    return rules


def width(rules, copies, neighbors, stats):
    """Dynamic programming over every processed set and every possible last copy."""
    size = 1 << len(rules)
    waiting, best, original = [0]*size, [0]*size, [0]*size
    bad = [[0]*size for _ in rules]
    for v, requirements in enumerate(rules):
        # Test masks containing v only, since held vertices have been processed.
        for choices in requirements:
            for mask in range(size):
                if mask >> v & 1 and not any(mask & witness == witness for witness in choices):
                    bad[v][mask] = 1
    for mask in range(1, size):
        last = mask & -mask
        original[mask] = original[mask ^ last] | (1 << copies[last.bit_length()-1])
        held = sum(row[mask] for row in bad)
        waiting[mask] = held
        seen = original[mask]
        frontier = [v for v, neighborhood in enumerate(neighbors) if seen >> v & 1 and neighborhood & ~seen]
        check(held >= len(frontier), "graph frontier exceeds held count")
        for v in frontier:
            check(any(c == v and bad[u][mask] for u, c in enumerate(copies)), "missing held copy")
        prev = size
        rest = mask
        while rest:
            b = rest & -rest
            prev = min(prev, best[mask ^ b])
            rest ^= b
        best[mask] = max(prev, held)
    stats["prefix sets"] += size
    check(waiting[-1] == 0, "last prefix")
    return best[-1], waiting


def direct_held(chains, pi, processed):
    """Literal definition, with coordinate comparison independent of the mask routine."""
    def compare(u, v):
        left = [pi[u][i]-x for x in pi[u]]
        right = [pi[v][i]-x for x in pi[v]]
        return all(x <= y for x, y in zip(left, right)) and (left != right or pi[u][0] <= pi[v][0])

    held = set()
    for v in processed:
        for i, chain in enumerate(chains):
            if v in chain:
                index = chain.index(v)
                if any(w not in processed for w in chain[max(0, index-1):index+2]):
                    held.add(v)
                continue
            below = [x for x in chain if compare(x, v)]
            above = [x for x in chain if compare(v, x)]
            if not below or not above:
                continue
            left, right = chain.index(below[-1]), chain.index(above[0])
            if left == right:
                if chain[left] not in processed:
                    held.add(v)
            elif not any(chain[j] in processed and chain[j+1] in processed for j in range(left, right)):
                held.add(v)
    return len(held)


def graph_checks():
    stats = Counter()
    widths = Counter()
    rng = Random(964)
    for n in range(1, 6):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for j, e in enumerate(all_edges) if mask >> j & 1]
            neighbors = [0 for _ in range(n)]
            for u, v in edges:
                neighbors[v] |= 1 << u
                neighbors[u] |= 1 << v
            # Merge two incident edges into a shortest path when their ends are nonadjacent.
            unused = set(edges)
            paths = []
            for u, v, w in permutations(range(n), 3):
                pair = {tuple(sorted((u, v))), tuple(sorted((v, w)))}
                if pair <= unused and not (neighbors[u] >> w & 1):
                    unused -= pair
                    paths.append((u, v, w))
            paths += sorted(unused)
            paths += [(i,) for i in range(n) if not neighbors[i]]
            paths = [p[::-1] if rng.randrange(2) else p for p in paths]
            chains, pi, copies = graph_instance(n, edges, paths, pad=mask % 2)
            rules = compile_demands(chains, pi, stats)
            stats["graphs"] += 1
            if len(copies) > 10:
                continue
            result, waiting = width(rules, copies, neighbors, stats)
            widths[result] += 1
            if len(copies) <= 5:
                for q, count in enumerate(waiting):
                    processed = {v for v in range(len(copies)) if q >> v & 1}
                    check(direct_held(chains, pi, processed) == count, "literal demands")
                brute = len(copies)
                for order in permutations(range(len(copies))):
                    q = cost = 0
                    for v in order:
                        q |= 1 << v
                        cost = max(cost, waiting[q])
                    brute = min(brute, cost)
                    stats["orders"] += 1
                check(result == brute, "permutation check")
    check(stats["graphs"] == 1099, "graph count")
    check(stats["ties"] > 0 and stats["intervals"] > 0, "coverage")
    print("Path covers", dict(sorted(stats.items())))
    print("Exact widths for covers with at most ten copies", dict(sorted(widths.items())))


def selector_checks():
    """Compare all actual selector constraints with the simple-cycle criterion."""
    rng = Random(31968)
    counts = Counter()
    for k in (2, 3, 4, 5):
        for trial in range(32):
            pi, chains = [], []
            for i in range(k):
                first = [rng.randint(-4, 4) for _ in range(k)]
                if trial == 0:
                    first = [-int(i == j) for j in range(k)]
                step = [rng.randint(-2, 2) for _ in range(k)]
                step[i] = 3
                if trial == 0:
                    step = [2*int(i == j) for j in range(k)]
                if trial == 1:
                    step = [1]*k
                if trial > 1 and trial % 7 == i:
                    chains.append([])
                    continue
                chains.append([len(pi), len(pi)+1])
                pi += [first, [a+b for a, b in zip(first, step)]]
            compile_demands(chains, pi, counts)
            vertices = range(len(pi))
            length = [[max(b-a for a, b in zip(p, q)) for q in pi] for p in pi]
            active = [i for i, chain in enumerate(chains) if chain]
            weight = {}
            for i, j in product(active, repeat=2):
                f, e = chains[i][0], chains[j][-1]
                weight[i, j] = pi[f][i]+length[f][e]-pi[e][j]
            negative = []
            for size in range(2, len(active)+1):
                for circuit in permutations(active, size):
                    if circuit[0] != min(circuit):
                        continue
                    edges = list(zip(circuit, circuit[1:]+circuit[:1]))
                    delta = sum(length[chains[i][0]][chains[j][-1]]-length[chains[i][0]][chains[i][-1]]
                                for i, j in edges)
                    check(delta == sum(weight[e] for e in edges), "cycle weight")
                    if delta < 0:
                        negative.append(sum(1 << i for i in circuit))
            for mask in range(1 << k):
                # An arc u,v,b means L(v)-L(u) <= b. Additional nodes are offsets.
                arcs = [(u, v, length[u][v]) for u in vertices for v in vertices]
                for i in active:
                    if not (mask >> i & 1):
                        continue
                    for v in vertices:
                        if precedes(pi[chains[i][0]], pi[v], i) and precedes(pi[v], pi[chains[i][-1]], i):
                            arcs.extend(((len(pi)+i, v, pi[v][i]), (v, len(pi)+i, -pi[v][i])))
                value = [0]*(len(pi)+k)
                for _ in value:
                    changed = False
                    for u, v, bound in arcs:
                        if value[v] > value[u] + bound:
                            value[v] = value[u] + bound
                            changed = True
                    if not changed:
                        break
                forbidden = any(mask & support == support for support in negative)
                check(forbidden == changed, "selector feasibility")
                counts["infeasible" if forbidden else "feasible"] += 1
    check(counts["infeasible"] and counts["feasible"], "trivial sample")
    print("Selector tests", counts["feasible"], "feasible,", counts["infeasible"], "infeasible")


def controls():
    check(not precedes((1, 1), (0, 0), 0), "incorrect reverse tie break")
    check(precedes((0, 0), (1, 1), 0), "incorrect forward tie break")
    check(precedes((0, 1), (-1, -1), 0), "strict coordinate change lost")
    try:
        graph_instance(3, [(0, 1), (1, 2), (0, 2)], [(0, 1, 2), (0, 2)])
    except ArithmeticError as exc:
        check(exc.args == ("not shortest",), "unexpected error")
    else:
        raise ArithmeticError("accepted a non-shortest path")
    try:
        compile_demands([[0, 1], []], [(1, 3), (1, 3)], Counter())
    except ArithmeticError as exc:
        check(exc.args == ("chain order",), "unexpected chain error")
    else:
        raise ArithmeticError("accepted identical potentials on a chain")
    print("Tie cases and invalid cover controls passed")


if __name__ == "__main__":
    graph_checks()
    selector_checks()
    controls()
