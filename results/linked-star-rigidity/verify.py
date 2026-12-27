"""Finite checks for linked-star rigidity. No external dependencies.

Run python3 -IB verify.py or python3 -IBO verify.py. Tests cover path
templates, reserves, rotations, and the local marked-path lemma. They do
not constitute a search of all critical colorings or a proof for all orders.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

counts = Counter()


def require(test, *context):
    if not test:
        raise AssertionError(context)


def path(p, n, m, spine, left, right, available, allowed):
    """Letters stand for disjoint sets. Repeated letters use fresh vertices.
    'allowed' gives the group pairs used by this template, including those
    with an individually specified edge, e.g. the first edge of SS(QS)*.
    """
    require(len(spine) == 2*p and len(left) == n and len(right) == m)
    used = Counter(spine + left + right)
    require(not (used - Counter(available)), (p, n, m, spine, used, available))
    edges = list(zip(spine, spine[1:]))
    edges += [(spine[0], x) for x in left] + [(spine[-1], x) for x in right]
    ok = set(allowed.split())
    require(all(u+v in ok or v+u in ok for u, v in edges), (spine, edges, ok))
    counts["path templates"] += 1


def check_parameters(p, n, m):
    counts["strict triples"] += 1
    a, b, g, k = n+p, m+p, n+m+2*p, p-1
    N = a+2*b-2
    require(max((a-1)+2*(b-1), 2*(a-1)+1, a+b-2+3) <= N)
    def run(*args):
        path(p, n, m, *args)
    cut = dict(Q=g-2, S=b-1, v=1)
    run("SQ"*p, "Q"*n, "S"*(m-1)+"Q", cut, "SQ QQ")
    run("SS"+"QS"*(p-1), "Q"*n, "Q"*m, cut, "SQ SS")
    run("Q"*(2*p-2)+"vS", "Q"*n, "S"*m, cut, "QQ Qv vS SS")
    stars = dict(X=a-1, Y=b-1, Z=b)
    run("ZX"*p, "X"*(n-1)+"Y", "Z"*m, stars, "ZX ZY")
    run("ZY"*p, "X"*n, "Z"*m, stars, "ZX ZY")
    run("YX"*p, "X"*(n-1)+"Z", "Y"*(m-1)+"Z", stars, "XY YZ XZ")
    if p == 2:
        return
    U = dict(U=p, Q=n+m+p-1, S=b-1)
    run("UQSQUU"+"QU"*(p-3), "Q"*n, "Q"*m, U, "UQ QS UU")
    run("UQ"*p, "Q"*n, "Q"*(m-1)+"S", U, "UQ QQ QS")
    run("SU"*(p-1)+"SQ", "Q"*n, "Q"*m, U, "SU SQ QQ")
    require(U['Q']-1-m-1 >= n)
    W, D = 3*k+2*m-2, k+2*m-2
    require(N-n-3 == W and W-2*k == D)
    require(2*(k+m-1)-D >= k and k+m-(k+1) == m-1)
    core = dict(r=1, b=1, A=n+1, C=2*k, D=D)
    run("bA"+"DC"*k, "A"*n, "D"*(m-1)+"r", core, "bA AD DC Cr")
    run("bC"+"DC"*k, "A"*n, "D"*(m-1)+"A", core, "bC DC bA CA")
    run("CAbC"+"DC"*(k-1), "A"*n, "D"*m, core, "CA Ab bC DC")
    run("rA"+"C"*(2*k-1)+"b", "A"*n, "D"*m, core, "rA AC CC Cb bD")
    run("C"+"DC"*k+"A", "A"*n, "D"*(m-1)+"b", core, "CD CA Ab AD")
    run("rAD"+"C"*(2*k-1), "A"*n, "D"*(m-1)+"C", core, "rA AD DC CC")
    require(2*k+1+n+1+m-1 == k+1+n+1+k+m-1 == g-1)


def root_arithmetic():
    arithmetic_cases = 0
    rotation_cases = 0

    for k in range(1, 21):
        for m in range(2, 21):
            h = k + m
            for e in range(k + m + 1):
                n = 2 * m + k - e
                N = n + 2 * m + 3 * (k + 1) - 2
                require(N == 4 * h + 1 - e)
                for t in range((e+1)//2, 2 * h + 1):
                    X = n + k + t
                    Y = 2 * h - t
                    delta = k + t - 1
                    require(X + Y + 1 == N)
                    arithmetic_cases += 1
                    if t >= h + 1:
                        require(delta >= 2 * k + m)
                        require(X - (2 * k + 1) - m >= n)
                        continue
                    H = h - t
                    require(Y >= h > 0)
                    if t <= k:
                        j = k + 1 - t
                        require(H == m + j - 1 >= m)
                        require((k + t) + j + 1 == 2 * k + 2)
                        require(X - (k + t) == n)
                    else:
                        require(H >= 0)
                        require(m - H == t - k)
                        require((2 * k) + 1 + 1 == 2 * k + 2)
                        require((k + t) - 2 * k >= m - H)
                        require(X - 2 * k - (m - H) == n)
                    if t == 0:
                        require(e == 0 and X == Y == 2 * h)
                        require(2 * (h + 1) * Y > X * Y)
                    else:
                        gap = (h + 1) * Y - H * X
                        require(gap == 2 * h - t + t * t + e * (h - t) > 0)
                        if t > k:
                            x_leaves = t - k - 1
                            require(x_leaves >= 0 and H + 1 + x_leaves == m)
                            require(delta >= 2 * k)
                            require(delta - 2 * k >= x_leaves)
                            require(X - (2 * k + 1) - x_leaves == n)
                        else:
                            j = k + 1 - t
                            require(k + t >= j + 1)
                            require(H + 1 - j == m)
                            for used_x in range(1, j + 1):
                                require(k + t > used_x)
                            for ell in range(1, j):
                                require(H + 1 > ell)
                                require(Y - ell >= 2 * h - k == n + e)
                            if e == 0:
                                ell = k - t
                                require(Y - ell == n)
                                require(X - n == k + t >= j + 1)
                                require(n >= H + 1)

    # Every no-XX word beginning in X and ending in Y is X Y, with
    # at most one further X inserted before each subsequent Y.
    # Check every such word with at most nine Y vertices and every
    # rotation at an X other than the initial vertex.
    for ell in range(1, 10):
        for insert_x in product((False, True), repeat=ell - 1):
            types = ["X", "Y"]
            for add_x in insert_x:
                if add_x:
                    types.append("X")
                types.append("Y")
            path = list(range(len(types)))
            old_edges = {frozenset((a, b)) for a, b in zip(path, path[1:])}
            fresh = len(path)
            kind = types + ["Y"]
            for i in range(1, len(path) - 1):
                if types[i] != "X":
                    continue
                x, z, y = path[i], path[i - 1], path[-1]
                require(types[i - 1] == "Y" and z != y)
                rotated = path[:i] + path[i:][::-1] + [fresh]
                require(rotated[0] == path[0] and kind[rotated[-1]] == "Y")
                require(len(set(rotated)) == len(rotated) == len(path) + 1)
                require(set(rotated) == set(path) | {fresh})
                require(sum(kind[v] == "Y" for v in rotated) == ell + 1)
                allowed = old_edges | {frozenset((z, y)), frozenset((x, fresh))}
                require(all(frozenset((a, b)) in allowed
                           for a, b in zip(rotated, rotated[1:])))
                require(all((kind[a], kind[b]) != ("X", "X")
                           for a, b in zip(rotated, rotated[1:])))
                rotation_cases += 1
    counts["degree splits"] = arithmetic_cases
    counts["rotations"] = rotation_cases


def cycle_paths():
    def check_path(vertices, expected):
        require(len(vertices) == expected)
        require(len(set(vertices)) == expected)


    for p in range(2, 16):
        for m in range(2, 16):
            for n in range(m, 2 * m + p):
                check_parameters(p, n, m)
                a, b = n + p, m + p
                g, N = a + b, a + 2 * b - 2
                require(a < 2 * b)
                require(N == n + 2 * m + 3 * p - 2)
                require(a + 1 <= g - 2)
                require(p + 1 <= b - 1)
                require(n + m + p - 1 <= g - 2)
                require((g - 2) - (2 * p - 2) >= n)
                require((b - 1) - 1 >= m)
                require(max(a + 2 * b - 3, 2 * a - 1, g + 1) <= N)
                require((a - 1) - p == n - 1)
                require(b - p == m)
                require((b - 1) - p == m - 1)
                if p >= 3:
                    q_size = n + m + p - 1
                    universal_spine = [
                        ('U', 0), ('Q', 0), ('S', 0),
                        ('Q', 1), ('U', 1), ('U', 2),
                    ]
                    for i in range(3, p):
                        universal_spine.extend([('Q', i - 1), ('U', i)])
                    check_path(universal_spine, 2 * p)
                    require(q_size - sum(t == 'Q' for t, _ in universal_spine) == n + m)
                    require(q_size - p - (m - 1) == n)
                    require(q_size - 1 - (m - 2) == n + p)
                    require(q_size - 1 - m - 1 == n + p - 3 >= n)
                    k = p - 1
                    require(N - (n + 1) - 2 == 3 * k + 2 * m - 2)
                    require(3 * k + 2 * m - 2 - 2 * k == k + 2 * m - 2)
                    require(2 * (k + m - 1) - (k + 2 * m - 2) == k)
                    require((k + m) - (k + 1) == m - 1)
                    require(2 * k + 1 + (n + 1) + (m - 1) == g - 1)
                    require((k + 1) + (n + 1) + (k + m - 1) == g - 1)
                    require(N - (g - 1) == b - 1)

    for k in range(2, 20):
        # The cycle-start spine uses k+1 vertices of D+, but only k of D'.
        start_spine = [('D+', 'bprime'), ('A', 0), ('D+', 'd'), ('C', 0)]
        for i in range(1, k):
            start_spine.extend([('D+', i), ('C', i)])
        check_path(start_spine, 2 * k + 2)
        require(sum(t == 'D+' for t, _ in start_spine) == k + 1)

        # A single E-E edge yields a spanning path between distinct J endpoints.
        red_ee_path = [('J', 0), ('E', 0), ('E', 1), ('J', 1)]
        for i in range(2, k):
            red_ee_path.extend([('E', i), ('J', i)])
        check_path(red_ee_path, 2 * k)
        require(red_ee_path[0][0] == red_ee_path[-1][0] == 'J')
        require(sum(
            red_ee_path[i][0] == red_ee_path[i + 1][0]
            for i in range(len(red_ee_path) - 1)
        ) == 1)

        cycle_size = 2 * k
        successor = {(z + 1) % cycle_size for z in range(cycle_size)}
        second_predecessor = {(z - 2) % cycle_size for z in range(cycle_size)}
        require(len(successor) == len(second_predecessor) == cycle_size)
        for z in range(cycle_size):
            reverse_arc = [(z - i) % cycle_size for i in range(cycle_size)]
            require(reverse_arc[-1] == (z + 1) % cycle_size)
            check_path([('r', 0), ('A', 0)] + [('C', t) for t in reverse_arc], 2 * k + 2)
            forward_arc = [(z + i) % cycle_size for i in range(cycle_size - 1)]
            omitted = (z - 1) % cycle_size
            require(omitted not in forward_arc)
            require(forward_arc[-1] == (z - 2) % cycle_size)
            require((omitted - forward_arc[-1]) % cycle_size == 1)
            check_path(
                [('r', 0), ('A', 0), ('D', 0)] + [('C', t) for t in forward_arc],
                2 * k + 2,
            )

    # Verify exactly the two-set allocation used in the neighborhood-union step.
    universe = set(range(6))
    subsets = [set(c) for size in range(7) for c in combinations(universe, size)]
    hall_cases = 0
    for X in subsets:
        for Y in subsets:
            for m in range(2, 7):
                if len(X) >= m - 1 and len(Y) >= 1 and len(X | Y) >= m:
                    hall_cases += 1
                    require(any(Y - set(chosen) for chosen in combinations(X, m - 1)))
    counts["leaf allocations"] = hall_cases


def replacement_anchors():
    for m in range(2, 31):
        for k in range(2, 48):
            for n in range(m, k + 2 * m + 1):
                counts["replacement anchor cases"] += 1
                p = k + 1
                a, b = n + p, m + p
                N = a + 2 * b - 2
                W, B, H = 3 * k + 2 * m - 2, 3 * k + 2 * m, 2 * k + 2 * m
                require(N == n + 2 * m + 3 * p - 2)
                require(N - (n + 1) - 2 == W)
                require(W - (2 * m - 1) == 3 * k - 1)
                if n < k:
                    d = k - n
                    used_H = n + 2 * d + 1
                    require(n + 1 + used_H == 2 * p)
                    require(H - used_H == n + 2 * m - 1 >= n + m)
                    require(H + 1 > 2 * d + 3)
                    require(H - 2 >= 2 * d + 1)
                    S = H - 1 - d
                    require(S == k + n + 2 * m - 1)
                    require(S - d >= n + 1)
                    require(H - n - 2 - d == k + 2 * m - 2 >= k)
                    require(S > d + 1 and S - 1 >= k + 1)
                    X, Y, delta = k + 1, B - k - 2, B - k - 2 - d
                    require(Y == 2 * k + 2 * m - 2)
                    require(delta == k + n + 2 * m - 2)
                    require(2 <= X <= delta <= Y <= 2 * delta - 2)
                    require(2 * X - 1 + 1 == 2 * p)
                    require(B - 2 * p - d == n + 2 * m - 2 >= n + m)
                else:
                    require(H - k - p == 2 * m - 1 >= m)
                    require(n + 1 >= p)
                    if n <= k + 2 * m - 2:
                        require(H - k >= n + 1)
                        require(H - n - 2 >= k)
                        require(n + 1 > k - 1)
                    else:
                        require(n + 1 >= b)
                        if n == k + 2 * m - 1:
                            require(H == a)
                        else:
                            require(n == k + 2 * m and H == a - 1)
                            require(n + 1 >= b + 1)
                            require(B - H == k)
                            initial = []
                            if k % 2:
                                initial.append(("A", 0))
                            for i in range(k // 2):
                                initial.extend((("A", i + 1), ("Z", i)))
                            require(len(initial) == k)
                            require(len(set(initial)) == k)
                            require(initial[0][0] == "A" and initial[-1][0] == "Z")
                            require(all(u[0] == "A" or v[0] == "A"
                                       for u, v in zip(initial, initial[1:])))
                            require(len(initial) + k + 2 == 2 * p)
                            require((n + 1 + k) - k == n + 1)
                            require(H - (k + 2) - (k - 1) == 2 * m - 1 >= m)
                            require(H >= b and n + 1 + k == a)

    # The two parity cycles: take the largest M permitted by M +/- 2 subset E.
    for k in range(2, 10):
        size, full = 2 * k, (1 << (2 * k)) - 1

        def shift(mask, steps):
            return ((mask << steps) | (mask >> (size - steps))) & full

        for count in range(1, k):
            for positions in combinations(range(size), count):
                counts["cyclic subsets"] += 1
                subset = sum(1 << i for i in positions)
                plus_one, minus_one = shift(subset, 1), shift(subset, size - 1)
                require(plus_one != minus_one)
                require((plus_one | minus_one).bit_count() >= count + 1)
                if count >= 2:
                    maximum_M = shift(subset, 2) & shift(subset, size - 2)
                    require((subset & ~maximum_M).bit_count() >= 2)
                    L = full ^ maximum_M
                    ell = k - count
                    require((L & ~subset).bit_count() >= 2 * ell)
                    require(1 + ell + 1 + count - 2 == k)
                    require((ell + 1) + (count - 2) + 1 == k)

    # Verify Jackson's pair-of-rows switch, including adjacent cyclic indices.
    for t in range(2, 25):
        original = {(('x', i), ('y', i)) for i in range(t)}
        original |= {(('x', (i + 1) % t), ('y', i)) for i in range(t)}
        for j in range(1, t):
            path = [('x', 0), ('w', 0), ('x', j)]
            for h in range(j - 1, 0, -1):
                path.extend((('y', h), ('x', h)))
            path.extend((('y', 0), ('v', 0), ('y', j)))
            for h in range(j + 1, t):
                path.extend((('x', h), ('y', h)))
            allowed = original | {(('x', 0), ('w', 0)), (('x', j), ('w', 0)),
                                  (('v', 0), ('y', 0)), (('v', 0), ('y', j))}
            require(len(path) == 2 * t + 2 == len(set(path)))
            require({v for v in path if v[0] == 'x'} == {('x', i) for i in range(t)})
            for u, v in zip(path, path[1:] + path[:1]):
                require((u, v) in allowed or (v, u) in allowed)
            counts["cycle switches"] += 1


def reserves():
    """Check all pure and mixed support counts, including the m=2 exception."""
    for k in range(2, 15):
        for m in range(2, 16):
            w = 3*k + 2*m - 2
            for red in range(w+1):
                for blue in range(w-red+1):
                    mixed = w - red - blue
                    if min(red, blue) + mixed < k:
                        continue
                    counts["support profiles"] += 1

                    # Choose a common prefix of the mixed vertices for both colors.
                    def select(pure):
                        if pure == 0:
                            return 0, min(mixed, m)
                        return min(pure, m-1), min(mixed, max(0, m-1-pure))

                    rr, rm = select(red)
                    bb, bm = select(blue)
                    if red == 0 and bm < rm and blue:
                        bb = min(bb, max(0, m-1-rm) if m == 2 else m-2)
                    if blue == 0 and rm < bm and red:
                        rr = min(rr, max(0, m-1-bm) if m == 2 else m-2)
                    marked = max(rm, bm)
                    require(rr+bb+marked <= 2*m-2)
                    require(w - (rr+bb+marked) >= 3*k)
                    for available, used in ((red, rr), (blue, bb)):
                        require(used <= available and marked <= mixed)
                        supported = used + marked
                        require(supported >= m or (supported == m-1 and used > 0)
                                or supported == available + mixed)


def marked_paths():
    """Check the largest j allowed for each size 2 ≤ |X| ≤ 4 and 3 ≤ |Y| ≤ 5.

    X-X edges are forbidden path steps. Sort the X neighborhoods of Y, then
    enumerate every Y-Y edge set and every eligible start, modulo Y relabeling.
    """
    def edges(rows, size, pairs, mask):
        adj = [0] * size + list(rows)
        for u, row in enumerate(rows, size):
            for x in range(size):
                if row >> x & 1:
                    adj[x] |= 1 << u
        for bit, (i, j) in enumerate(pairs):
            if mask >> bit & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        return adj

    def has_path(adj, size, start, target):
        def dfs(u, seen, need):
            if not need:
                return True
            candidates = adj[u] & ~seen
            while candidates:
                nxt = candidates & -candidates
                v = nxt.bit_length() - 1
                if dfs(v, seen | nxt, need - (v >= size)):
                    return True
                candidates ^= nxt
            return False
        return dfs(start, 1 << start, target)

    # One marked vertex just requires an edge. With two marked vertices, a
    # useful negative control has one additional private X-neighbor per mark.
    bad = edges((3, 5, 9), 4, (), 0)
    require(not has_path(bad, 4, 0, 2))
    for size in range(2, 5):
        for ny in range(3, 6):
            pairs = list(combinations(range(size, size+ny), 2))
            # At d ≥ 2 each marked vertex has two or more X-neighbors.
            # For ny=5, check j=3 only to keep the largest search small.
            j = (ny+1)//2
            patterns = [r for r in range(1 << size) if r.bit_count() >= j]
            for rows in combinations_with_replacement(patterns, ny):
                # A larger d weakens the total-degree hypothesis. It suffices
                # to check the largest d permitted by the cross degrees.
                d = min(r.bit_count() for r in rows)
                for mask in range(1 << len(pairs)):
                    adj = edges(rows, size, pairs, mask)
                    if min(row.bit_count() for row in adj[size:]) < size + j - d - 1:
                        continue
                    counts["marked path graphs"] += 1
                    for start in range(size):
                        if adj[start].bit_count() >= j:
                            require(has_path(adj, size, start, j))
                            counts["eligible starting vertices"] += 1

if __name__ == "__main__":
    root_arithmetic()
    cycle_paths()
    replacement_anchors()
    reserves()
    marked_paths()
    for key in sorted(counts):
        print(key, counts[key])
    print("PASS")
