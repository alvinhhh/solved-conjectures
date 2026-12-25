#!/usr/bin/env python3
"""Exhaustive check of combinatorial models for the inverse monoid Inn(S) of
partial inner automorphisms, for four monoids S of (partial) maps of the
chain [n] = {1 < ... < n}.  Maps act on the right.

For g, h in S the generator phi_{g,h} is the partial map a -> h a g of S
with domain {a : gh a = a = a gh}.  Inn(S) is computed directly as the
closure of the identity under right multiplication by all generators, and
compared, as a set of graphs, with the set of maps listed by a model.

  O_n    full nondecreasing maps; model: maps theta_sigma of proper subsets
         of the chain of points and cuts, plus the identity.
  PO_n   nondecreasing partial maps; model: codes, the map on the empty
         function alone, and the identity.
  PT_n   all partial maps; model: codes, the map on the empty function
         alone, and conjugation by every permutation.
  POI_n  increasing partial injections; model: a -> u^-1 a u for u in POI_n.

Standard library only; output is deterministic.  Exit status 0 means that
every comparison succeeded.  The option --full adds PO_4 (slower).
"""
import hashlib
import sys
import time
from itertools import combinations, permutations, product
from math import comb, factorial, perm

FAILURES = []


def check(cond, text):
    if not cond:
        FAILURES.append(text)
        print("  DISCREPANCY: " + text)
        sys.stdout.flush()
    return cond


# ---------------------------------------------------------------- monoids
# A partial map of [n] is a tuple t of length n; t[x-1] is the image of x,
# and 0 means undefined.

def mul(a, b):
    return tuple(b[y - 1] if y else 0 for y in a)


def all_partial(n):
    return [t for t in product(range(n + 1), repeat=n)]


def nondecreasing(t):
    last = 0
    for y in t:
        if y:
            if y < last:
                return False
            last = y
    return True


def increasing(t):
    last = 0
    for y in t:
        if y:
            if y <= last:
                return False
            last = y
    return True


def monoid(kind, n):
    if kind == "O":
        return [t for t in product(range(1, n + 1), repeat=n) if nondecreasing(t)]
    if kind == "PO":
        return [t for t in all_partial(n) if nondecreasing(t)]
    if kind == "PT":
        return all_partial(n)
    return [t for t in all_partial(n) if increasing(t)]


# ------------------------------------------------- direct computation
# A partial map of S is a tuple of pairs (i, j) of indices, sorted by i.

def direct(S):
    N = len(S)
    idx = {a: i for i, a in enumerate(S)}
    tab = [[idx[mul(a, b)] for b in S] for a in S]
    dom = {}
    gens = set()
    for g in range(N):
        tg = tab[g]
        for h in range(N):
            s = tg[h]
            d = dom.get(s)
            if d is None:
                ts = tab[s]
                d = [a for a in range(N) if ts[a] == a and tab[a][s] == a]
                dom[s] = d
            th = tab[h]
            gens.add(tuple((a, tab[th[a]][g]) for a in d))
    one = tuple((a, a) for a in range(N))
    gens.add(one)
    gdicts = [dict(p) for p in sorted(gens)]
    seen = {one}
    frontier = [one]
    while frontier:
        nxt = []
        for p in frontier:
            for gd in gdicts:
                q = tuple((a, gd[b]) for a, b in p if b in gd)
                if q not in seen:
                    seen.add(q)
                    nxt.append(q)
        frontier = nxt
    return idx, gens, seen


def idempotents(maps):
    c = 0
    for p in maps:
        d = dict(p)
        if tuple((a, d[b]) for a, b in p if b in d) == p:
            c += 1
    return c


def digest(maps):
    h = hashlib.sha256()
    for p in sorted(maps):
        h.update(repr(p).encode())
    return h.hexdigest()[:16]


def graph(pairs):
    return tuple(sorted(pairs))


# ------------------------------------------------------------ model: O_n
# Chain L_n: the point i is coded 2i, the cut i' (between i and i+1) 2i+1.

def chain(n):
    return list(range(2, 2 * n + 1))


def is_skeleton(T):
    if len(T) % 2 == 0:
        return False
    return all(t % 2 == i % 2 for i, t in enumerate(T))


def proper_subsets(n):
    L = chain(n)
    out = set()
    for size in range(1, 2 * n - 2, 2):
        for K in combinations(L, size):
            if is_skeleton(K):
                for m in range(len(K) + 1):
                    out.update(combinations(K, m))
    return sorted(out)


def all_subsets(n):
    L = chain(n)
    return [T for m in range(len(L) + 1) for T in combinations(L, m)]


def theta_maps(n, S, idx, subsets):
    data = []
    for a in S:
        vals = sorted(set(a))
        jumps = [2 * i + 1 for i in range(1, n) if a[i - 1] != a[i]]
        data.append((idx[a], vals, jumps, set(2 * v for v in vals) | set(jumps)))
    by_word = {}
    for T in subsets:
        by_word.setdefault(tuple(t % 2 for t in T), []).append(T)
    out = set()
    for group in by_word.values():
        doms = [(T, [d for d in data if d[3] <= set(T)]) for T in group]
        for T, D in doms:
            for U in group:
                sig = dict(zip(T, U))
                pairs = []
                for i, vals, jumps, _ in D:
                    nv = [sig[2 * v] // 2 for v in vals]
                    nj = [(sig[c] - 1) // 2 for c in jumps]
                    b = tuple(nv[sum(1 for c in nj if c < x)] for x in range(1, n + 1))
                    pairs.append((i, idx[b]))
                out.add(graph(pairs))
    return out


def formula_O(n, squared):
    if n == 1:
        return 1
    e = 2 if squared else 1
    total = 2 + (n * n if squared else n)
    for k in range(2, n):
        for m in range(0, n):
            for p in range(0, min(k - 1, m) + 1):
                if k + m - p <= n - 1:
                    total += comb(k - 1, p) * comb(m + 1, p + 1) * comb(n + p, k + m) ** e
    return total


def model_O(n, S, idx):
    one = tuple((i, i) for i in range(len(S)))
    maps = theta_maps(n, S, idx, proper_subsets(n))
    maps.add(one)
    return maps, {}


# ------------------------------------------------ model: PO_n and PT_n


def binomial_sign(b, i):
    """Coefficient of z**i in (1-z)**b for any integer b."""
    if b < 0:
        return comb(i - b - 1, i)
    return (-1)**i * comb(b, i)


def partitions(a, j):
    """Number of partitions of a named elements into j nonempty classes."""
    counts = [1] + [0] * j
    for _ in range(a):
        counts = [0] + [counts[t-1] + t * counts[t] for t in range(1, j+1)]
    return counts[j]


def formula_partial(kind, n):
    ordered = kind == "PO"
    size = 2 if ordered else 1 + factorial(n)
    idem = 2
    for k in range(1, n):
        for m in range(1, n):
            for u in range(k+1):
                for j in range(min(m, k-u)+1):
                    d = m-j
                    r = k+d
                    if r >= n or (j == 0) != (u == k):
                        continue
                    if ordered:
                        words = comb(m+u, m) * comb(m, j)
                        if j:
                            words *= comb(k-u-1, j-1)
                        terms = n-r
                        power = m+k-u
                        placements = sum(
                            binomial_sign(j-u-1, terms-i) * 2**i * comb(power+i-1, i)
                            for i in range(terms+1))
                        size += words * placements**2
                        idem += words * placements
                    else:
                        dist = sum((-1)**i * comb(d, i) * (m+1-i)**(n-k)
                                   for i in range(d+1))
                        sources, rest = divmod(
                            comb(n, k) * comb(k, u) * partitions(k-u, j) * dist,
                            factorial(d))
                        check(rest == 0, "nonintegral source count")
                        transfers = perm(n, k) * dist
                        size += sources * transfers
                        idem += sources
    return size, idem


def block_families(n):
    """Nonempty collections of disjoint nonempty subsets of [n], each listed
    once, blocks in the order of their least elements."""
    res = []

    def rec(x, blocks):
        if x > n:
            if blocks:
                res.append(tuple(tuple(b) for b in blocks))
            return
        rec(x + 1, blocks)
        for i in range(len(blocks)):
            rec(x + 1, blocks[:i] + [blocks[i] + [x]] + blocks[i + 1:])
        rec(x + 1, blocks + [[x]])

    rec(1, [])
    return res


def rank(A, H):
    return len(A) + sum(1 for B in H if not set(B) & set(A))


def configurations(kind, n):
    out = []
    values = [A for m in range(1, n + 1) for A in combinations(range(1, n + 1), m)]
    for H in block_families(n):
        if kind == "PO" and any(H[i][-1] >= H[i + 1][0] for i in range(len(H) - 1)):
            continue
        for A in values:
            if rank(A, H) >= n:
                continue
            if kind == "PO" and any(B[0] < x < B[-1] and x not in B for x in A for B in H):
                continue
            out.append((A, H))
    return out


def side(x, B):
    if x in B:
        return 0
    return -1 if x < B[0] else 1


def functions(kind, n, A, H, idx):
    """Functions constant on each block, possibly undefined on whole blocks,
    undefined off the blocks, with values in A, and lying in the monoid.
    Returned as (index, tuple of block values)."""
    out = []
    for choice in product((0,) + A, repeat=len(H)):
        f = [0] * n
        for B, v in zip(H, choice):
            for x in B:
                f[x - 1] = v
        f = tuple(f)
        if f in idx:
            out.append((f, choice))
    return out


def transfer(n, choice, alpha, beta, H2):
    f = [0] * n
    for j, v in enumerate(choice):
        if v:
            w = alpha[v]
            for x in H2[beta[j]]:
                f[x - 1] = w
    return tuple(f)


def model_partial(kind, n, S, idx):
    N = len(S)
    one = tuple((i, i) for i in range(N))
    empty = idx[(0,) * n]
    confs = configurations(kind, n)
    by_shape = {}
    for A, H in confs:
        by_shape.setdefault((len(A), len(H)), []).append((A, H))
    code_graphs = {}
    ncodes = 0
    for (na, nh), group in sorted(by_shape.items()):
        if kind == "PT":
            aperms = list(permutations(range(na)))
            bperms = list(permutations(range(nh)))
        else:
            aperms = [tuple(range(na))]
            bperms = [tuple(range(nh))]
        for A, H in group:
            F = functions(kind, n, A, H, idx)
            for A2, H2 in group:
                for ap in aperms:
                    alpha = {A[i]: A2[ap[i]] for i in range(na)}
                    for beta in bperms:
                        if kind == "PT":
                            ok = all((x in H[j]) == (alpha[x] in H2[beta[j]])
                                     for x in A for j in range(nh))
                        else:
                            ok = all(side(x, H[j]) == side(alpha[x], H2[j])
                                     for x in A for j in range(nh))
                        if not ok:
                            continue
                        ncodes += 1
                        pairs = []
                        bad = False
                        for f, choice in F:
                            f2 = transfer(n, choice, alpha, beta, H2)
                            if f2 not in idx:
                                bad = True
                                break
                            pairs.append((idx[f], idx[f2]))
                        if bad:
                            check(False, "%s_%d: a code maps out of the monoid" % (kind, n))
                            continue
                        key = graph(pairs)
                        code_graphs[key] = code_graphs.get(key, 0) + 1
    maps = set(code_graphs)
    extra = ((empty, empty),)
    units = set()
    if kind == "PT":
        for u in permutations(range(1, n + 1)):
            inv = [0] * n
            for x, y in enumerate(u):
                inv[y - 1] = x + 1
            inv = tuple(inv)
            units.add(graph((idx[a], idx[mul(mul(inv, a), u)]) for a in S))
    else:
        units.add(one)
    info = {
        "configurations": len(confs),
        "codes": ncodes,
        "code maps": len(maps),
        "codes sharing a map": sum(c for c in code_graphs.values() if c > 1),
        "unit maps": len(units),
        "overlap codes/units/empty": len(maps & units) + (extra in maps) + (extra in units),
    }
    maps.add(extra)
    maps |= units
    return maps, info


# ------------------------------------------------------- model: POI_n

def model_POI(n, S, idx):
    N = len(S)
    tab = {}
    maps = set()
    for u in S:
        inv = [0] * n
        for x, y in enumerate(u):
            if y:
                inv[y - 1] = x + 1
        inv = tuple(inv)
        e = mul(u, inv)
        pairs = []
        for a in S:
            if mul(e, a) == a and mul(a, e) == a:
                pairs.append((idx[a], idx[mul(mul(inv, a), u)]))
        maps.add(graph(pairs))
    return maps, {"conjugating elements": N}


# ----------------------------------------------------------------- driver

RANGE = {"O": 4, "PO": 3, "PT": 3, "POI": 4}
FULL = {"O": 4, "PO": 4, "PT": 3, "POI": 4}


def run(kind, n):
    S = monoid(kind, n)
    idx, gens, closure = direct(S)
    if kind == "O":
        model, info = model_O(n, S, idx)
    elif kind == "POI":
        model, info = model_POI(n, S, idx)
    else:
        model, info = model_partial(kind, n, S, idx)
    name = "%s_%d" % (kind, n)
    same = closure == model
    print("%-6s |S|=%-4d generators=%-5d closure=%-6d model=%-6d idempotents=%-5d %s %s" % (
        name, len(S), len(gens), len(closure), len(model), idempotents(closure),
        "EQUAL" if same else "DIFFERENT", digest(closure)))
    if not same:
        only_m = sorted(model - closure)
        only_c = sorted(closure - model)
        check(False, "%s: %d maps only in the model, %d only in the closure" % (
            name, len(only_m), len(only_c)))
        for label, lst in (("model only", only_m), ("closure only", only_c)):
            if lst:
                p = min(lst, key=len)
                print("    %s, smallest example: %s" % (
                    label, [(S[a], S[b]) for a, b in p][:6]))
    check(gens <= model, "%s: a generator is missing from the model" % name)
    check(idempotents(model) == idempotents(closure) or not same,
          "%s: idempotent counts differ" % name)
    if info:
        print("       " + ", ".join("%s=%d" % kv for kv in info.items()))
    if kind in ("PO", "PT"):
        expected = formula_partial(kind, n)
        check(expected == (len(closure), idempotents(closure)),
              "%s: order and idempotent counts disagree with %s" % (name, expected))
        print("       formula order=%d, formula idempotents=%d" % expected)
        check(info["codes"] == info["code maps"],
              "%s: %d codes give only %d maps" % (name, info["codes"], info["code maps"]))
        check(info["overlap codes/units/empty"] == 0,
              "%s: a code map coincides with a unit map or the empty-function map" % name)
        check(len(model) == info["codes"] + info["unit maps"] + 1,
              "%s: model size is not codes + units + 1" % name)
    if kind == "O":
        check(len(closure) == formula_O(n, True),
              "%s: order %d, formula %d" % (name, len(closure), formula_O(n, True)))
        check(idempotents(closure) == formula_O(n, False),
              "%s: idempotents %d, formula %d" % (name, idempotents(closure), formula_O(n, False)))
        loose = theta_maps(n, S, idx, all_subsets(n))
        loose.add(tuple((i, i) for i in range(len(S))))
        print("       formula order=%d, formula idempotents=%d, maps from all subsets (properness dropped)=%d" % (
            formula_O(n, True), formula_O(n, False), len(loose)))
        check(model <= loose, "%s: proper maps not among all-subset maps" % name)
        check(n != 3 or len(loose) == 44, "O_3: all-subset count is %d, not 44" % len(loose))
    if kind == "POI":
        check(idempotents(closure) == 2**n, "%s: unexpected idempotent count" % name)
        check(len(model) == len(S) == comb(2 * n, n),
              "%s: conjugations are not in bijection with the monoid" % name)
    sys.stdout.flush()
    return len(closure), idempotents(closure)


def main():
    t0 = time.time()
    top = FULL if "--full" in sys.argv[1:] else RANGE
    summary = []
    for kind in ("O", "PO", "PT", "POI"):
        for n in range(1, top[kind] + 1):
            summary.append((kind, n) + run(kind, n))
    print()
    for kind in ("O", "PO", "PT", "POI"):
        print("%-4s orders      %s" % (kind, [r[2] for r in summary if r[0] == kind]))
        print("%-4s idempotents %s" % (kind, [r[3] for r in summary if r[0] == kind]))
    sys.stderr.write("elapsed %.1fs\n" % (time.time() - t0))
    if FAILURES:
        print("RESULT: %d DISCREPANCIES" % len(FAILURES))
        for f in FAILURES:
            print("  " + f)
        return 1
    print("RESULT: ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
