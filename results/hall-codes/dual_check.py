#!/usr/bin/env python3
"""Bounded, independent finite checks; no third-party modules or local imports.

Run with python3 -IB dual_check.py or python3 -IBO dual_check.py.
The exact-cover search makes no assumption on the form of the centers.
It checks the prediction and a case without coprimality.
"""

import itertools
import math
import sys
from dataclasses import dataclass


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


@dataclass(frozen=True)
class Case:
    factors: tuple
    q: int
    n: int
    f: tuple
    label: str


def prepare(case):
    require(bool(case.factors) and all(r >= 1 for r in case.factors),
            case.label + ': invalid cyclic factors')
    require(case.q >= 2 and all(case.q % d for d in
            range(2, math.isqrt(case.q) + 1)), case.label + ': q not prime')
    require(case.n >= 0, case.label + ': negative n')
    points = tuple(itertools.product(*(range(r) for r in case.factors)))
    index = {p: i for i, p in enumerate(points)}
    m, h = len(points), case.q ** case.n
    require(len(case.f) == m and all(0 <= v < h for v in case.f),
            case.label + ': invalid f')
    add = tuple(tuple(index[tuple((a + b) % r for a, b, r in
                zip(x, u, case.factors))] for u in points) for x in points)
    sub = tuple(tuple(index[tuple((a - b) % r for a, b, r in
                zip(x, u, case.factors))] for u in points) for x in points)
    return m, h, add, sub


def partition_rows(case, m, h, sub):
    """Row b is b-A: it covers exactly the g with g+a=b for some a."""
    rows = []
    for p in range(m):
        for y in range(h):
            row = 0
            for x in range(m):
                row |= 1 << (sub[p][x] * h + (y - case.f[x]) % h)
            require(row.bit_count() == m, case.label + ': malformed translate')
            rows.append(row)
    return tuple(rows)


def exact_partitions(rows, size):
    """Enumerate all B whose rows partition G, without a graph restriction."""
    full = (1 << size) - 1
    incident = tuple(tuple(b for b, row in enumerate(rows) if row >> g & 1)
                     for g in range(size))
    solutions = set()

    def visit(covered, chosen):
        if covered == full:
            code = tuple(sorted(chosen))
            require(code not in solutions, 'exact-cover search repeated a code')
            solutions.add(code)
            return
        uncovered = full ^ covered
        g = (uncovered & -uncovered).bit_length() - 1
        for b in incident[g]:
            row = rows[b]
            if not row & covered:
                visit(covered | row, chosen + (b,))

    visit(0, ())
    return solutions


def direct_unique(code, case, m, h, add):
    """Literal definition: for every g, count the a with g+a in B."""
    members = set(code)
    for p in range(m):
        for y in range(h):
            count = sum(add[p][x] * h + (y + case.f[x]) % h in members
                        for x in range(m))
            if count != 1:
                return False
    return True


def period_groups(case, m, add):
    return tuple(frozenset(u for u in range(m) if all(
        (case.f[add[x][u]] - case.f[x]) % (case.q ** j) == 0
        for x in range(m))) for j in range(case.n + 1))


def check_case(case, coprime=True, brute_subsets=False):
    m, h, add, sub = prepare(case)
    require((math.gcd(case.q, m) == 1) == coprime,
            case.label + ': wrong coprimality class')
    groups = period_groups(case, m, add)
    for j, group in enumerate(groups):
        require(0 in group and all(sub[a][b] in group for a in group for b in group),
                case.label + ': period set is not a subgroup')
        if j:
            require(group <= groups[j - 1], case.label + ': periods not nested')
    predicted_origin = math.prod(len(groups[i + 1]) ** ((case.q - 1) * case.q ** i)
                                 for i in range(case.n))
    predicted_all = m * predicted_origin
    rows = partition_rows(case, m, h, sub)
    exact = exact_partitions(rows, m * h)
    require(all(len(code) == h and direct_unique(code, case, m, h, add)
                for code in exact), case.label + ': invalid exact partition')
    if brute_subsets:
        brute = {code for code in itertools.combinations(range(m * h), h)
                 if direct_unique(code, case, m, h, add)}
        require(exact == brute, case.label + ': exact-cover/subset mismatch')

    # These pairwise constraints are the theorem literally, not a recursive
    # generator that could accidentally build in the desired code count.
    constraints = tuple((y, z, groups[i + 1]) for i in range(case.n)
                        for y in range(h) for z in range(y)
                        if (y - z) % (case.q ** i) == 0)
    graph_codes, allowed_codes = set(), set()
    for b in itertools.product(range(m), repeat=h):
        code = tuple(sorted(b[y] * h + y for y in range(h)))
        # Independent partition test of this graph by disjoint translates.
        covered = 0
        works = True
        for point in code:
            if covered & rows[point]:
                works = False
                break
            covered |= rows[point]
        if works:
            require(covered == (1 << (m * h)) - 1,
                    case.label + ': disjoint graph failed to cover G')
            graph_codes.add(code)
        allowed = all(sub[b[y]][b[z]] in group for y, z, group in constraints)
        if allowed:
            allowed_codes.add(code)
        if coprime:
            require(works == allowed, case.label + ': graph iff failed')

    exact_graphs = {code for code in exact if len({point % h for point in code}) == h}
    require(graph_codes == exact_graphs, case.label + ': graph/exact-cover mismatch')
    origin = sum(0 in code for code in exact)
    allowed_origin = sum(0 in code for code in allowed_codes)
    require(allowed_origin == predicted_origin and len(allowed_codes) == predicted_all,
            case.label + ': criterion count formula failed')
    if coprime:
        require(exact == graph_codes == allowed_codes,
                case.label + ': graph classification failed')
        require(origin == predicted_origin and len(exact) == predicted_all,
                case.label + ': code count formula failed')
    else:
        require(exact != graph_codes and graph_codes != allowed_codes,
                case.label + ': negative control did not break both classifications')
        require(origin != predicted_origin and len(exact) != predicted_all,
                case.label + ': negative control did not break counts')
        require((len(exact), len(graph_codes), len(allowed_codes), origin,
                 predicted_origin) == (27, 6, 3, 9, 1),
                case.label + ': unexpected negative-control result')
        # A working nonconstant graph violates K_1={0}; a nongraph also works.
        require((0, 5, 7) in graph_codes - allowed_codes,
                case.label + ': missing graph counterexample b(y)=2y')
        require((0, 3, 6) in exact - graph_codes,
                case.label + ': missing horizontal nongraph counterexample')
    return len(exact), origin, len(graph_codes), tuple(map(len, groups))


def main():
    cases = []
    # Exhaust every function in these small families, including all n=0 cases.
    families = [((1,), 2, 0), ((3,), 2, 0), ((2, 2), 3, 0),
                ((1,), 2, 2), ((3,), 2, 1), ((3,), 2, 2),
                ((2,), 3, 1), ((2,), 3, 2), ((2, 2), 3, 1)]
    for factors, q, n in families:
        for f in itertools.product(range(q ** n), repeat=math.prod(factors)):
            cases.append(Case(factors, q, n, f, f'P={factors},q={q},n={n},f={f}'))
    special = Case((2, 2), 3, 2, (0, 1, 3, 4), 'noncyclic, n=2')
    cases.append(special)
    graphs_checked = 0
    special_result = None
    for case in cases:
        m, h = math.prod(case.factors), case.q ** case.n
        result = check_case(case, brute_subsets=(m * h <= 12))
        graphs_checked += m ** h
        if case == special:
            special_result = result
    # Explicitly certify nonsymmetry under x -> -x in an exhaustive family.
    require(any(c.factors == (3,) and c.n == 2 and c.f == (0, 1, 2) for c in cases),
            'nonsymmetric sample omitted')
    require(special_result == (16, 4, 16, (4, 2, 1)),
            'unexpected noncyclic n=2 result')
    negative = check_case(Case((3,), 3, 1, (0, 1, 2), 'noncoprime control'),
                          coprime=False, brute_subsets=True)
    print(f'PASS: {len(cases)} coprime cases; {graphs_checked} graph candidates')
    print('PASS: exhaustive arbitrary-subset cross-checks for ambient order <=12')
    print(f'PASS: noncyclic n=2: codes={special_result[0]}, '
          f'through_origin={special_result[1]}, |K_j|={special_result[3]}')
    print(f'PASS: noncoprime control: codes={negative[0]}, '
          f'graphs={negative[2]}, through_origin={negative[1]}; '
          'criterion predicts 3 codes and 1 through origin')


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(f'FAIL: {type(exc).__name__}: {exc}', file=sys.stderr)
        sys.exit(1)
