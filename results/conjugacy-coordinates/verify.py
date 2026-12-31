"""Check the two separation criteria and the rectangular example.

The commutator test uses the component characterization of the quotient.
All labelled tables of orders 1 to 3 and order 4 with zero fixed at 0 are
included. The last example is the 15-element product in RECTANGLES.md.
"""

from itertools import product


def require(ok, name, table=None, detail=None):
    if not ok:
        raise SystemExit(f"FAIL {name}\ntable={table!r}\ndetail={detail!r}")


def tables(n, fixed_zero=False):
    """Direct assignments, rejecting nonassociative tables immediately."""
    cells = [(a, b) for a in range(n) for b in range(n)
             if not fixed_zero or (a and b)]
    for values in product(range(n), repeat=len(cells)):
        t = [[0] * n for _ in range(n)]
        for (a, b), value in zip(cells, values):
            t[a][b] = value
        if all(t[t[a][b]][c] == t[a][t[b][c]]
               for a in range(n) for b in range(n) for c in range(n)):
            yield t


def check(t, expected_labels=None):
    n = len(t)
    S = range(n)
    identity = next((e for e in S if all(t[e][a] == a == t[a][e]
                                        for a in S)), None)
    if identity is None:
        identity = n
        m = [row + [a] for a, row in enumerate(t)] + [list(range(n + 1))]
    else:
        m = t
    M = range(len(m))
    zero = next((z for z in S if all(t[z][a] == z == t[a][z]
                                    for a in S)), None)
    annihilator = [frozenset(z for z in M if m[z][a] == zero)
                   if zero is not None else frozenset() for a in M]

    # Raw equation (1): choose the two admissible witnesses independently.
    admissible = [[any(m[a][u] == m[u][b]
                       and annihilator[a] == annihilator[m[a][u]] for u in M)
                   for b in S] for a in S]
    c = [[admissible[a][b] and admissible[b][a] for b in S] for a in S]

    # Actual transitive closure of primary multiplication steps.
    primary = [[a == b for b in S] for a in S]
    for x in M:
        for y in M:
            a, b = m[x][y], m[y][x]
            if a < n and b < n:
                primary[a][b] = primary[b][a] = True
    for k in S:
        for a in S:
            for b in S:
                primary[a][b] |= primary[a][k] and primary[k][b]

    # In a finite semigroup every element is an epigroup element. Its finite
    # cyclic subsemigroup contains exactly one idempotent, a^omega.
    omega = []
    for a in S:
        powers = set()
        x = a
        while x not in powers:
            powers.add(x)
            x = m[x][a]
        ids = [x for x in powers if m[x][x] == x]
        require(len(ids) == 1, "cyclic idempotent", t, (a, ids))
        omega.append(ids[0])
    group_part = [m[a][omega[a]] for a in S]

    # Actual trace relation, using exactly the four Theorem 4.5(4) equations.
    trace = [[any(m[a][g] == m[g][b] and m[b][h] == m[h][a]
                  and m[g][h] == omega[a] and m[h][g] == omega[b]
                  for g in M for h in M) for b in S] for a in S]
    primary_diagonal = all(a == b or not (c[a][b] and primary[a][b])
                           for a in S for b in S)
    trace_diagonal = all(a == b or not (c[a][b] and trace[a][b])
                         for a in S for b in S)

    inverse_pairs = [(u, v) for u in M for v in M
                     if m[m[u][v]][u] == u and m[m[v][u]][v] == v]
    inverse_commutes = all(m[u][v] == m[v][u] for u, v in inverse_pairs)
    # In a maximal subgroup the group part equals the element.
    abelian_groups = all(m[a][b] == m[b][a] for a in S for b in S
                         if omega[a] == omega[b]
                         and group_part[a] == a and group_part[b] == b)

    covered = [[False] * n for _ in S]
    cross_covered = [[False] * n for _ in S]
    primary_local = primary_fibres = trace_fibres = True
    for u in M:
        for v in M:
            for s in S:
                for q in S:
                    w, other = m[s][v], m[q][u]
                    if w != m[u][q] or other != m[v][s]:
                        continue
                    if (annihilator[w] == annihilator[m[w][u]]
                            and annihilator[other] == annihilator[m[other][v]]
                            and w != other):
                        primary_local = False
                    b1 = {a for a in S if m[a][u] == s and m[v][a] == q
                          and annihilator[a] == annihilator[w]}
                    b2 = {a for a in S if m[a][v] == q and m[u][a] == s
                          and annihilator[a] == annihilator[other]}
                    B = b1 | b2
                    for a in b1:
                        for b in b2:
                            cross_covered[a][b] = cross_covered[b][a] = True
                    for a in B:
                        for b in B:
                            covered[a][b] = True
                            if a != b:
                                trace_fibres &= group_part[a] != group_part[b]
                                if w == other:
                                    primary_fibres &= not primary[a][b]
    require(covered == c, "B union equals raw admissibility", t)
    require(cross_covered == c, "B cross-parts cover raw admissibility", t)
    require(primary_diagonal == (primary_local and primary_fibres),
            "primary theorem", t,
            (primary_diagonal, primary_local, primary_fibres))
    require(trace_diagonal == (inverse_commutes and abelian_groups and trace_fibres),
            "trace theorem", t,
            (trace_diagonal, inverse_commutes, abelian_groups, trace_fibres))

    # For the corner criteria, require for every inverse pair
    # uv=vu=p and centrality of u in p M p; then test every p and every w.
    idempotents = [p for p in M if m[p][p] == p]
    corners = {p: {m[m[p][x]][p] for x in M} for p in idempotents}
    central_inverses = all(m[u][v] == m[v][u]
                           and all(m[u][x] == m[x][u]
                                   for x in corners[m[u][v]])
                           for u, v in inverse_pairs)
    corner_trace = corner_primary = True
    for p in idempotents:
        for w in corners[p]:
            fibre = [a for a in S if m[a][p] == w == m[p][a]
                     and annihilator[a] == annihilator[w]]
            for a in fibre:
                for b in fibre:
                    if a != b:
                        corner_trace &= group_part[a] != group_part[b]
                        corner_primary &= not primary[a][b]
    require(trace_diagonal == (central_inverses and corner_trace),
            "trace corner criterion", t,
            (trace_diagonal, central_inverses, corner_trace))
    require(primary_diagonal == (central_inverses and corner_primary),
            "primary corner criterion", t,
            (primary_diagonal, central_inverses, corner_primary))
    if central_inverses:
        compressed = []
        for a in S:
            valid = [p for p in idempotents if m[a][p] == m[p][a]
                     and annihilator[m[a][p]] == annihilator[a]]
            least = [p for p in valid if all(m[p][q] == p == m[q][p] for q in valid)]
            require(len(least) == 1, "least idempotent", t, (a, least))
            compressed.append(m[a][least[0]])
        require(all(c[a][b] == (compressed[a] == compressed[b]) for a in S for b in S),
                "canonical c coordinate", t)

    if expected_labels is not None:
        for label, relation in zip(expected_labels, (c, primary, trace)):
            require(all(relation[a][b] == (label[a] == label[b]) for a in S for b in S),
                    "rectangle class", t, label)
            records = {(label[a], label[b], label[t[a][b]]) for a in S for b in S}
            require(len(records) == len(set(label)) ** 2, "congruence", t)
        rows, pcols, tcols = expected_labels
        for cols in (pcols, tcols):
            require(len(set(zip(rows, cols))) == n, "joint coordinates", t)
            allowed = {(row, col) for row in set(rows) for col in set(cols)
                       if row[0] == (col[0] > 0) and cols[row[1]][1] == col[1]}
            require(set(zip(rows, cols)) == allowed, "allowed pairs", t)
    return primary_diagonal, trace_diagonal


def rectangle():
    # B has zero, e01, e12, e02 and identity in that order.
    def bmul(x, y):
        if x == 4:
            return y
        if y == 4:
            return x
        return 3 if (x, y) == (1, 2) else 0

    carrier = list(product(range(3), range(5)))
    t = [[5 * min(i, j) + bmul(x, y) for j, y in carrier] for i, x in carrier]
    rows = [(i > 0, x) for i, x in carrier]
    pcols = [(i, 0 if x == 3 else x) for i, x in carrier]
    tcols = [(i, x == 4) for i, x in carrier]
    require(check(t, (rows, pcols, tcols)) == (True, True), "product diagonal", t)
    print("product", len(t), "c classes", len(set(rows)),
          "primary components", len(set(pcols)), "trace classes", len(set(tcols)))


def main():
    total = 0
    for n, fixed_zero in [(1, False), (2, False), (3, False), (4, True)]:
        count = primary_count = trace_count = 0
        for table in tables(n, fixed_zero):
            p, tr = check(table)
            count += 1
            primary_count += p
            trace_count += tr
        total += count
        print(f"PASS order={n} fixed_zero={fixed_zero} associative={count} "
              f"primary_diagonal={primary_count} trace_diagonal={trace_count}", flush=True)
    print(f"PASS all {total} tables")
    rectangle()


if __name__ == "__main__":
    main()
