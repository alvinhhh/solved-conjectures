#!/usr/bin/env python3
"""Exact checks that the graphs H(k,l,b) are often not extremal.

H(k,l;a,b) is a clique K_k and a complete bipartite graph K_{a,b} joined by a
path with l internal vertices; the path ends at a vertex p of the clique and at
a vertex q of the side A, |A| = a.  Its order is n = k+l+a+b.  The family is
H(k,l,b) = H(k,l;b,b) with k,b >= 2 and l >= 1.

lam(G) is the second smallest eigenvalue of the normalized Laplacian and G^c is
the complement.  Two quantities are compared at fixed order:
    F: max(lam(G), lam(G^c))        S: lam(G) + lam(G^c)
Three modifications of the family are considered:
    "K_{b,b+1}"  H(k,l;a,b) with |a-b| = 1
    "A+edge"     H(k,l,b) plus one edge inside A minus q
    "K-edge"     H(k,l,b) minus one edge inside K_k minus p

Method.  By Sylvester's law of inertia, the number of normalized Laplacian
eigenvalues below t equals the number of negative squares of the quadratic form
L - tD.  This is computed by symmetric elimination over the rationals.
Vertices that are twins are merged into blocks: a vector supported on one block
with sum zero is an eigenvector for 1 (independent block) or (d+1)/d (clique
block), so for t <= 1 only vectors constant on blocks matter.
Floating point is used only to print the size of gaps.

Usage: python3 verify.py [M-N] [section ...]
With no arguments, run controls through order 11 and one witness per objective.
For extended tests use controls, sweep, named-F, named-S, range-1000 or range-3000.
M-N specifies the orders in sweep (default 7-40). Pass all for the full suite.
"""
import sys
from fractions import Fraction as Q


def require(ok, message):
    if not ok:
        raise SystemExit("FAILED: " + message)


# ---------------------------------------------------------------- inertia

def negatives(rows):
    """Number of negative squares of a symmetric form, rows[i] = {j: entry}."""
    rows = {i: {j: x for j, x in r.items() if x} for i, r in rows.items()}
    count = 0
    while rows:
        i = next((i for i in rows if i in rows[i]), None)
        if i is None:                       # every diagonal entry is zero
            i = next((i for i in rows if rows[i]), None)
            if i is None:
                break                       # the remaining form is zero
            # Replace x_j by x_j + x_i: the form gains the square 2 m_ij x_i^2.
            j = next(iter(rows[i]))
            old = dict(rows[j])
            for h, x in old.items():
                if h != i:
                    add(rows, i, h, x)
            rows[i][i] = 2 * old[i]
        row = rows.pop(i)
        pivot = row.pop(i)
        count += pivot < 0
        for j in row:
            del rows[j][i]
        items = list(row.items())
        for s, (j, x) in enumerate(items):
            c = Q(x) / pivot
            for h, y in items[s:]:
                add(rows, j, h, -c * y)
    return count


def add(rows, i, j, x):
    value = rows[i].get(j, 0) + x
    for u, v in ((i, j), (j, i)):
        if value:
            rows[u][v] = value
        else:
            rows[u].pop(v, None)


# ----------------------------------------------------------------- graphs

class Blocks:
    """A graph given by twin blocks: sizes, clique flags, joined block pairs."""

    def __init__(self, name, blocks, joins):
        self.name = name
        self.size = {i: s for i, (s, _) in blocks.items() if s}
        self.clique = {i: c for i, (_, c) in blocks.items()}
        self.nbr = {i: set() for i in self.size}
        self.cell = {}
        for i, j in joins:
            if i in self.size and j in self.size:
                self.nbr[i].add(j)
                self.nbr[j].add(i)
        self.n = sum(self.size.values())
        self.out = {i: sum(self.size[j] for j in self.nbr[i]) for i in self.size}
        self.deg = {i: self.out[i] + (self.size[i] - 1) * self.clique[i]
                    for i in self.size}

    def below(self, t, complement=False):
        """Number of eigenvalues < t of the graph or its complement, t <= 1."""
        require(0 <= t <= 1, "threshold outside [0,1]")
        s, n = self.size, self.n
        rows = {i: {j: -s[i] * s[j] for j in self.nbr[i]} for i in s}
        for i in s:
            rows[i][i] = s[i] * (self.out[i] - (0 if complement else t * self.deg[i]))
        if complement:
            # L(G^c) = nI - J - L(G).  Subtracting J = 1 1^T is the same as
            # eliminating one extra variable with pivot 1 and border 1.
            rows = {i: {j: -x for j, x in r.items()} for i, r in rows.items()}
            for i in s:
                rows[i][i] += s[i] * (n - t * (n - 1 - self.deg[i]))
                rows[i]["J"] = s[i]
            rows["J"] = dict(s) | {"J": 1}
        return negatives(rows)

    def connected(self, complement=False):
        blocks = set(self.size)
        near = ((lambda i: blocks - self.nbr[i] - {i}) if complement
                else (lambda i: self.nbr[i]))
        return len(blocks) > 1 and reach(next(iter(blocks)), near) == blocks


def reach(start, near):
    seen, stack = {start}, [start]
    while stack:
        for j in near(stack.pop()):
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return seen


def H(k, l, a, b, change=""):
    """H(k,l;a,b), optionally with change "A+edge" or "K-edge"."""
    cut = 2 if change == "K-edge" else 0
    new = 2 if change == "A+edge" else 0
    require(k >= 2 and l >= 1 and a >= 2 and b >= 2 and k - 1 >= cut
            and a - 1 >= new, "bad parameters")
    blocks = {"K2": (cut, 0), "K": (k - 1 - cut, 1), "p": (1, 0)}
    blocks.update({i: (1, 0) for i in range(1, l + 1)})
    blocks.update({"q": (1, 0), "A": (a - 1 - new, 0), "A2": (new, 1), "B": (b, 0)})
    path = ["p", *range(1, l + 1), "q"]
    joins = [("K2", "K"), ("K2", "p"), ("K", "p"), *zip(path, path[1:]),
             ("q", "B"), ("A", "B"), ("A2", "B")]
    name = f"H({k},{l};{a},{b})" + (" " + change if change else "")
    G = Blocks(name, blocks, joins)
    G.shape = (k, l)
    return G


def literal(k, l, a, b, change=""):
    """The same graph as adjacency sets, written edge by edge.

    Vertices: path 1..l, clique l+1..l+k with p = l+1, then A with q = l+k+1,
    then B."""
    n = k + l + a + b
    p, q = l + 1, l + k + 1
    edges = {(i, j) for i in range(p, q) for j in range(i + 1, q)}
    edges |= {(i, j) for i in range(q, q + a) for j in range(q + a, n + 1)}
    walk = [p, *range(1, l + 1), q]
    edges |= set(zip(walk, walk[1:]))
    if change == "K-edge":
        edges.remove((p + 1, p + 2))
    if change == "A+edge":
        edges.add((q + 1, q + 2))
    adj = {i: set() for i in range(1, n + 1)}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def below_literal(adj, t):
    """Number of eigenvalues < t from the full matrix L - tD."""
    rows = {i: {j: -1 for j in adj[i]} for i in adj}
    for i in adj:
        rows[i][i] = len(adj[i]) * (1 - t)
    return negatives(rows)


def complement_literal(adj):
    return {i: set(adj) - adj[i] - {i} for i in adj}


# ------------------------------------------------------------- comparisons

def upper(G, complement, bits):
    """Least u in 2^-bits Z with lam < u; hence u - 2^-bits <= lam < u."""
    if complement not in G.cell:
        require(G.below(Q(1), complement) >= 2, "lam >= 1")
        G.cell[complement] = (0, 0)
    # cell (c, e) records the proved bracket c/2^e <= lam < (c+1)/2^e.
    c, e = G.cell[complement]
    while e < bits:
        c, e = 2 * c, e + 1
        if G.below(Q(c + 1, 1 << e), complement) <= 1:
            c += 1
    G.cell[complement] = (c, e)
    return Q((c >> (e - bits)) + 1, 1 << bits)


def guess(G):
    """Approximations of lam(G) and lam(G^c).  They only choose which numbers
    are tested first; every conclusion is drawn from exact counts."""
    k, l = G.shape
    n, m = G.n, k + l
    return (Q(1, (l + 1) * (k * k + 1)),
            Q(2 * (m * (n - m - 1) - 3), (n + m) * (n - m)))


def value_upper(G, kind, bits):
    """u with u - 2*2^-bits <= value < u."""
    x, y = upper(G, False, bits), upper(G, True, bits)
    return max(x, y) if kind == "F" else x + y


def at_least(G, kind, s):
    """Decide whether the value of G is >= s."""
    if kind == "F":
        return G.below(s, True) <= 1 or G.below(s) <= 1
    if s <= 1:                      # lam^c >= a and lam >= s-a for a good a
        for scale in (Q(1023, 1024), Q(7, 8)):
            a = max(Q(0), min(s, scale * guess(G)[1]))
            if s - a <= 1 and G.below(a, True) <= 1 and G.below(s - a) <= 1:
                return True
    for bits in (8, 12, 16, 20, 24, 32, 64, 128, 256):
        y = upper(G, True, bits)
        x_hi, x_lo = s - y, s - y + Q(1, 1 << bits)
        # Here s - x_lo <= lam^c < s - x_hi.
        if x_lo <= 0 or (x_lo <= 1 and G.below(x_lo) <= 1):
            return True
        if x_hi > 1 or (x_hi > 0 and G.below(x_hi) >= 2):
            return False
    raise SystemExit("FAILED: undecided comparison for " + G.name)


def minimum(graphs, kind, bits):
    """(u, G) with u - 2*2^-bits <= minimum < u, and value of G < u."""
    best = min(graphs, key=lambda G: max(guess(G)) if kind == "F" else sum(guess(G)))
    u = value_upper(best, kind, bits)
    for G in graphs:
        if G is not best and not at_least(G, kind, u):
            new = value_upper(G, kind, bits)
            if new < u:
                u, best = new, G
    return u, best


def compare(family, others, kind, known=None):
    """Sign of (minimum over others) - (minimum over family), with witnesses.
    The dictionary known stores results for the same family and kind."""
    known = {} if known is None else known
    for bits in (48, 96, 192):
        if bits not in known:
            known[bits] = minimum(family, kind, bits)
        u, G = known[bits]
        v, W = minimum(others, kind, bits)
        if abs(u - v) >= Q(2, 1 << bits):
            return (-1 if v < u else 1), G, W, u, v
    return 0, G, W, u, v


def candidates(n, change="", top=None):
    """All graphs of one type of order n with k+l <= top."""
    out = []
    for m in range(3, min(n - 4, top or n) + 1):
        if change == "K_{b,b+1}":
            if (n - m) % 2 == 0:
                continue
            h = (n - m) // 2
            sides, edit = [(h, h + 1), (h + 1, h)], ""
        else:
            if (n - m) % 2:
                continue
            sides, edit = [((n - m) // 2,) * 2], change
        for k in range(2, m):
            for a, b in sides:
                if min(a, b) < 2 or (edit == "A+edge" and a < 3) or (
                        edit == "K-edge" and k < 3):
                    continue
                out.append(H(k, m - k, a, b, edit))
    return out


def cutoff(n, s):
    """Every H(k,l;a,b) of order n with k+l > cutoff has lam(G^c) >= s.

    (1) lam(G^c) >= (n - max(k,a+b) - 4)/(n-1): L(G) is the sum of the
        Laplacians of K_k u K_{a,b} and of a path, of norms max(k,a+b) and < 4.
    (2) lam(G^c) >= min(1/2, (k-2)/(n-1)): test functions are centred at their
        mean over V minus K_k.
    If k+l >= 4+s(n-1), then (1) suffices unless k > n-4-s(n-1), and then (2)
    does, given the two conditions required below."""
    require(s <= Q(1, 2) and 2 * s * (n - 1) <= n - 6, "cutoff not applicable")
    x = 4 + s * (n - 1)
    return -(-x.numerator // x.denominator) - 1


# ------------------------------------------------------------------ checks

TYPES = ("K_{b,b+1}", "A+edge", "K-edge")


def controls():
    def full(n, edges):
        adj = {i: set() for i in range(n)}
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        return adj

    def exact(adj, value, mult, name):
        eps = Q(1, 10**9)
        require(below_literal(adj, value) == 1
                and below_literal(adj, value + eps) == 1 + mult, name)

    done = 0
    for n in range(3, 10):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        exact(full(n, pairs), Q(n, n - 1), n - 1, "complete graph")
        exact(full(2 * n, [(i, n + j) for i in range(n) for j in range(n)]),
              Q(1), 2 * n - 2, "complete bipartite graph")
        # Two copies of K_n sharing one extra dominating vertex: 2/(order-1).
        two = pairs + [(i + n, j + n) for i, j in pairs]
        exact(full(2 * n + 1, two + [(i, 2 * n) for i in range(2 * n)]),
              Q(1, n), 1, "K_1 join 2K_n")
        done += 3
    exact(full(4, [(0, 1), (1, 2), (2, 3)]), Q(1, 2), 1, "path P_4")
    exact(full(6, [(i, (i + 1) % 6) for i in range(6)]), Q(1, 2), 2, "cycle C_6")
    # Forms whose diagonal vanishes, and a semidefinite one.
    require(negatives({0: {1: 1}, 1: {0: 1}}) == 1, "hyperbolic plane")
    require(negatives({i: {j: 1 for j in range(3) if j != i} for i in range(3)}) == 2,
            "K_3 adjacency form")
    require(negatives({i: {0: 1, 1: 1} for i in range(2)}) == 0, "semidefinite form")
    # A disconnected graph has at least two eigenvalues below every t > 0.
    require(below_literal(full(4, [(0, 1), (2, 3)]), Q(1, 10**9)) == 2, "2K_2")
    # A comparison with its roles exchanged must change sign.
    a, b = [H(4, 2, 248, 247)], [H(4, 1, 248, 248)]
    require(compare(a, b, "F")[0] == -compare(b, a, "F")[0] != 0, "exchange")
    require(compare(a, a, "S")[0] == 0, "equal graphs must tie")
    return done + 8


def check_literal(last):
    """Blocks against full matrices for every graph of order <= last."""
    graphs = tests = 0
    probes = [Q(1, 50), Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)]
    for n in range(7, last + 1):
        for change in ("",) + TYPES:
            for G in candidates(n, change):
                k, rest = G.name[2:].split(",", 1)
                l, rest = rest.split(";")
                a, b = rest.split(")")[0].split(",")
                adj = literal(int(k), int(l), int(a), int(b),
                              change if "edge" in change else "")
                graphs += 1
                if "edge" not in change:            # the two bounds in cutoff()
                    big, k = max(int(k), int(a) + int(b)), int(k)
                    t = max(Q(n - big - 4, n - 1), min(Q(1, 2), Q(k - 2, n - 1)))
                    require(G.below(t, True) <= 1, "cutoff bounds, " + G.name)
                for comp in (False, True):
                    g = complement_literal(adj) if comp else adj
                    require(len(g) == n == G.n and G.connected(comp)
                            and len(reach(1, g.__getitem__)) == n, G.name)
                    u = upper(G, comp, 24)
                    for t in probes + [u, u - Q(1, 1 << 24)]:
                        require(below_literal(g, t) == G.below(t, comp), G.name)
                        tests += 1
    return graphs, tests


def sweep(first, last):
    """Which modifications beat the whole family, for every order first..last."""
    wins = {}
    sizes = 0
    for n in range(first, last + 1):
        family = candidates(n)
        others = {c: candidates(n, c) for c in TYPES}
        for G in family + sum(others.values(), []):
            require(G.n == n and G.connected() and G.connected(True), G.name)
            sizes += 1
        for kind in "FS":
            known = {}
            for c in TYPES:
                sign = compare(family, others[c], kind, known)[0] if others[c] else None
                wins.setdefault((kind, c, sign), []).append(n)
    return sizes, wins


def ranges(ns):
    """Compact list, runs of consecutive integers as a-b."""
    out = []
    for n in ns:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return " ".join(str(a) if a == b else f"{a}-{b}" for a, b in out)


def named(n, kind, W, bits=112):
    """Prove that W beats every family member of order n; return the bounds."""
    require(W.n == n and W.connected() and W.connected(True), W.name)
    s = value_upper(W, kind, bits)
    top = cutoff(n, s)
    family = candidates(n, top=top)
    require(all(at_least(G, kind, s) for G in family), W.name + " does not win")
    u, G = minimum(family, kind, bits)
    low = u - Q(2, 1 << bits)
    # Members beyond the first cutoff are only known to have value >= s.
    # Those between the cutoffs for s and low are therefore computed as well.
    extra = [X for X in candidates(n, top=cutoff(n, low)) if sum(X.shape) > top]
    require(all(at_least(X, kind, low) for X in extra), "second bound, " + W.name)
    return s, low, G, len(family) + len(extra)


NAMED = [
    (501, "F", (4, 2, 248, 247)), (1000, "F", (5, 2, 497, 496)),
    (10000, "F", (9, 4, 4994, 4993)),
    (1001, "F", (5, 2, 497, 497, "A+edge")),
    (4801, "F", (7, 4, 2395, 2395, "K-edge")),
    (501, "S", (6, 2, 247, 246)), (1000, "S", (7, 2, 496, 495)),
    (2000, "S", (8, 3, 995, 994)), (10000, "S", (12, 5, 4992, 4991)),
    (100000, "S", (21, 10, 49984, 49985)),
]


def run_controls(last=14):
    print("controls passed:", controls())
    print("orders 7-%d, full matrices: %d graphs, %d inertia comparisons"
          % (last, *check_literal(last)))


def run_sweep(first, last):
    sizes, wins = sweep(first, last)
    print(f"orders {first}-{last}, exhaustive: {sizes} graphs")
    label = {-1: "beats the family", 1: "loses to the family", 0: "undecided",
             None: "no such graph"}
    for (kind, c, sign), ns in sorted(wins.items(), key=str):
        print(f"  {kind} {c:9} {label[sign]:19} ({len(ns)}): {ranges(ns)}")


def run_named(kind):
    print(f"named graphs for {kind}: value < first bound < second bound <= "
          "value of every H(k,l,b)")
    for n, which, args in NAMED:
        if which != kind:
            continue
        W = H(*args)
        s, u, G, count = named(n, kind, W, 112 if kind == "F" else 48)
        require(s < u, "no gap for " + W.name)
        print(f"  n={n} {W.name}: {s} < {u}, "
              f"gap {float(u - s):.2e}, comparison member {G.name}, {count} computed",
              flush=True)
    if kind == "S":
        low, high = Q(251512586, 10**10), Q(252726, 10**7)
        require(not at_least(H(7, 2, 496, 495), "S", low)
                and all(at_least(G, "S", high)
                        for G in candidates(1000, top=cutoff(1000, high))),
                "decimal bounds, n=1000")
        print("  n=1000: bounds 0.0251512586 and 0.0252726 confirmed")


def run_range(first, last, s):
    won = []
    for n in range(first, last + 1):
        # The cutoff is valid because both minima turn out to lie below s.
        top = cutoff(n, s)
        sign, _, _, u, v = compare(candidates(n, top=top),
                                   candidates(n, "K_{b,b+1}", top), "S")
        require(max(u, v) < s and sign, f"order {n}")
        if sign < 0:
            won.append(n)
    print(f"S, K_{{b,b+1}} beats the family for these n in {first}-{last}:", *won)


def main():
    args = sys.argv[1:]
    if not args:
        run_controls(11)
        for n, kind, args in ((501, "F", (4, 2, 248, 247)),
                              (1000, "S", (7, 2, 496, 495))):
            s, u, _, count = named(n, kind, H(*args), 48)
            require(s < u, "threshold separation")
            print(f"n={n}, {kind}, {count} members computed: witness < {s} < {u} <= family")
        print("Checks passed")
        return
    if args == ["all"]:
        args = []
    orders = args.pop(0) if args and args[0][0].isdigit() else "7-40"
    first, last = map(int, orders.split("-"))
    require(7 <= first <= last, "orders must satisfy 7 <= M <= N")
    sections = {"controls": run_controls,
                "sweep": lambda: run_sweep(first, last),
                "named-F": lambda: run_named("F"),
                "named-S": lambda: run_named("S"),
                "range-1000": lambda: run_range(1000, 1023, Q(26, 1000)),
                "range-3000": lambda: run_range(3000, 3015, Q(12, 1000))}
    require(set(args) <= set(sections), "sections are " + " ".join(sections))
    for name in args or sections:
        sections[name]()
    print("PASSED:", *(args or sections))


if __name__ == "__main__":
    main()
