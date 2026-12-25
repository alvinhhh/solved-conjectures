"""Construct and check the exchange path. Voters and slots are numbered from 1."""
from itertools import combinations, permutations, product


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Election:
    """Rankings are best first, in the supplied voter order. Labels are integers or strings."""

    def __init__(self, profile, q, k):
        rows = [tuple(row) for row in profile]
        require(rows and rows[0], "empty profile or ranking")
        self.n, self.q, self.k = len(rows), q, k
        self.first = rows[0]
        m = len(self.first)
        require(type(q) is int and q >= 1 and type(k) is int and 1 <= k <= m
                and self.n // q <= k, "invalid threshold or budget")
        require(all(type(c) in (int, str) for row in rows for c in row), "non-scalar rank")
        self.C = frozenset(self.first)
        require(all(len(row) == len(set(row)) == m and set(row) == self.C for row in rows),
                "rankings must be strict permutations of the same candidates")
        self.ranks = [{c: i for i, c in enumerate(row)} for row in rows]
        self.order = self.ranks[0].__getitem__
        for a, b in combinations(self.first, 2):
            crossed = False
            for rank in self.ranks:
                require(not crossed or rank[b] < rank[a], "pair crosses twice")
                crossed = rank[b] < rank[a]
        self.pivots = [rows[i - 1][0] for i in range(q, self.n + 1, q)]
        self.K = frozenset(self.pivots)
        require(self.stable(self.K), "unstable target")

    def support(self, c, S):
        # Count all individual voters directly, without using the window lemma.
        return sum(all(row[c] < row[d] for d in S) for row in self.ranks)

    def stable(self, S):
        return all(self.support(c, S) < self.q for c in self.C - S)

    def committee(self, members):
        members = tuple(members)
        S = frozenset(members)
        require(len(members) == len(S) == self.k and S <= self.C, "invalid committee")
        require(self.stable(S), "unstable committee")
        return S

    def check(self, path, left, right):
        require(path and frozenset(path[0]) == frozenset(left)
                and frozenset(path[-1]) == frozenset(right), "wrong endpoints")
        require(len(path) - 1 <= 3 * self.k + len(self.K) <= 4 * self.k, "diameter bound")
        prev = None
        for members in path:
            S = self.committee(members)
            require(prev is None or len(prev ^ S) == 2, "invalid exchange")
            prev = S

    def _arm(self, start, evict):
        walk, active = [start], start
        k, q, order = self.k, self.q, self.order

        def step(S):
            # Lift a virtual step, keeping every currently unnecessary filler eligible.
            nonlocal active
            require(len(S) <= k and len(S - active) <= 1 and len(active - S) <= 1
                    and S <= self.C and self.stable(S), "invalid virtual step")
            H = walk[-1]
            missing = S - H
            if missing:
                spare = H - S
                require(len(missing) == 1 and spare, "cannot lift")
                out = evict(sorted(spare, key=order))
                require(out in spare, "invalid filler choice")
                walk.append(self.committee((H - {out}) | missing))
            require(S <= walk[-1], "lost active member")
            active = frozenset(S)

        B, W, slots = set(), set(start), {}
        last_x = self.n + 1
        while True:
            r = k - len(B)
            A = set(self.first[:min(map(order, B), default=len(self.C))])
            N = max((self.support(c, B) for c in A), default=0)
            require(W <= A and len(W) <= r and active == B | W
                    and N < min(last_x, (r + 1) * q)
                    and all(self.support(c, B) < q for c in self.C - A), "descent invariant")
            if N < q:
                for w in sorted(W, key=order):
                    step(active - {w})
                break

            while True:
                require(W, "missing active candidate")
                v = max(W, key=order)
                a = next((i for i, row in enumerate(self.ranks, 1)
                          if min(active, key=row.__getitem__) == v), None)
                if a is not None:
                    break
                W.remove(v)
                step(B | W)

            P = W - {v}
            u = min((c for c in A if order(c) >= order(v)), key=self.ranks[a - 1].__getitem__)
            require(self.stable(B | P | {u}) and all(self.support(c, B | {u}) < q
                    for c in A if order(c) > order(u)), "auxiliary protection")
            last_x = x = min(r * q, N)
            require(1 <= N - q + 1 <= x <= self.n, "window start bound")
            z = min(self.first[:order(u) + 1], key=self.ranks[x - 1].__getitem__)
            U = {w for w in P if order(w) < order(z)}
            # u certifies protection. Only z can enter the current set here.
            if z not in W:
                step(B | P | {z})
            for w in sorted(active - B - {z} - U, key=order):
                step(active - {w})
            slots[r] = z
            B, W = B | {z}, U

        descent = len(walk) - 1
        require(descent <= k and active == B, "reservation bound")
        # Separate slots preserve duplicates until the last copy disappears.
        for j, t in enumerate(self.pivots, 1):
            if j in slots:
                require(all(row[t] <= row[slots[j]] for row in self.ranks[j * q - 1:]),
                        "pivot loses to reservation")
            slots[j] = t
            step(set(slots.values()))
        for j in range(len(self.pivots) + 1, k + 1):
            if j in slots:
                del slots[j]
                step(set(slots.values()))
        require(active == self.K and len(walk) - 1 - descent <= len(self.K), "installation bound")
        return walk

    def path(self, left, right, evict=lambda spare: spare[0]):
        """Return a simple path. evict chooses one label from the eligible fillers."""
        left, right = self.committee(left), self.committee(right)
        walk, other = self._arm(left, evict), self._arm(right, evict)
        goal = other[-1]
        for out, new in zip(sorted(walk[-1] - goal, key=self.order),
                            sorted(goal - walk[-1], key=self.order), strict=True):
            walk.append((walk[-1] - {out}) | {new})
        walk.extend(reversed(other[:-1]))
        self.check(walk, left, right)
        simple = []
        for S in walk:
            if S in simple:
                del simple[simple.index(S) + 1:]
            else:
                simple.append(S)
        self.check(simple, left, right)
        return simple


def negative_controls():
    def reject(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise RuntimeError("negative control accepted")

    for rows in [[], ["aab"], ["abc", "abd"], ["ab", "ba", "ab"], [[("a", "b"), "c"]]]:
        reject(Election, rows, 2, 1)
    for q, k in [(0, 1), (1, 0), (1, 3), (1, 1), (1.5, 2)]:
        reject(Election, ["ab", "ab"], q, k)
    e = Election(["abcd"], 1, 2)
    a, b, c = map(frozenset, ("ab", "ac", "bc"))
    for bad in ("aa", "a", "az", "bc"):
        reject(e.path, a, bad)
    reject(e.check, [a, c, b], a, b)
    reject(e.check, [a, b], b, a)
    reject(e.check, [a, a], a, a)
    reject(e.check, [a, b] * 4 + [a], a, a)
    reject(Election(["abcd"], 2, 2).check, [a, frozenset("cd")], a, frozenset("cd"))
    reject(Election(["abcd", "bcad"], 2, 3).path, "acd", "abc", lambda spare: "a")


def exercise(rows, q, k, evict):
    e = Election(rows, q, k)
    committees = [S for S in map(frozenset, combinations(e.first, k)) if e.stable(S)]
    require(committees, "no stable committee")
    count = 0
    for i, left in enumerate(committees):
        # All unordered pairs for three candidates. Cycle through the larger examples.
        for right in committees[i:] if len(e.C) == 3 else [committees[i - 1]]:
            e.path(left, right, evict)
            count += 1
    return count


def main():
    negative_controls()
    # Either c or d can make way for b. The two lifts take different routes.
    e = Election(["abcd", "bcad"], 2, 3)
    for evict, expected in [(min, ["acd", "abd", "abc"]), (max, ["acd", "abc"])]:
        require(e.path("acd", "abc", evict) == list(map(frozenset, expected)), "filler route")
    profiles, paths = 0, 2
    # Fix voter 1 by relabelling. Generate crossing profiles independently by inversion inclusion.
    first = "abc"
    inv = {p: {(a, b) for a, b in combinations(first, 2) if p.index(a) > p.index(b)}
           for p in permutations(first)}
    for n in range(1, 4):
        for tail in product(inv, repeat=n - 1):
            if any(not inv[a] <= inv[b] for a, b in zip(tail, tail[1:])):
                continue
            profiles += 1
            for q in range(1, n + 2):
                for k in range(max(1, n // q), 4):
                    paths += exercise((first,) + tail, q, k, min)
    examples = [
        (["abcdef", "abcdef", "bcadef", "bcadef", "cbadef", "cbadef", "cbadef"], 2, 4),
        (["abcdef", "bacdef", "bcadef", "dcbaef", "edcbaf", "fedcba"], 3, 3),
        (["zxq"] * 4 + ["qxz"], 2, 2),  # z in P at x = N - q + 1
        (["abcdef"] * 4, 2, 4),
        (["abcdef", "fedcba"], 3, 3),
    ]
    for rows, q, k in examples:
        for evict in (min, max):
            paths += exercise(rows, q, k, evict)
    print(f"PASS: {profiles} exhaustive profiles, {len(examples) + 1} examples, {paths} paths, negative controls")


if __name__ == "__main__":
    main()
