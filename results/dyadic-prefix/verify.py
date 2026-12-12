#!/usr/bin/env python3
"""Exact checks for permuted dyadic prefixes; Python standard library only."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
import json
import sys


class CheckFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def dyadic(exponent):
    return F(1, 1 << exponent) if exponent >= 0 else F(1 << -exponent)


def geometric_moments(a):
    """Exact sums of (1,j,j*j)*2**(-j) for j >= a."""
    mass = dyadic(a - 1)
    return mass, mass * (a + 1), mass * (a * a + 2 * a + 3)


def error(moments):
    mass, first, second = moments
    return second - first * first / mass


def subtract(left, right):
    return tuple(x - y for x, y in zip(left, right))


@lru_cache(None)
def geometric_solution(q):
    """Cost in units p_a, and every optimal sequence of starts relative to a."""
    if q == 1:
        return F(4), ((0,),)
    best, paths = None, []
    for length in range(1, 4):
        # a=1 is arbitrary: translation leaves scaled variance unchanged.
        cell = subtract(geometric_moments(1), geometric_moments(1 + length))
        rest_cost, rest_paths = geometric_solution(q - 1)
        cost = 2 * error(cell) + dyadic(length) * rest_cost
        candidates = [(0,) + tuple(length + x for x in path) for path in rest_paths]
        if best is None or cost < best:
            best, paths = cost, candidates
        elif cost == best:
            paths.extend(candidates)
    return best, tuple(paths)


class Distribution:
    def __init__(self, prefix_exponents):
        self.exponents = tuple(prefix_exponents)
        self.k = len(self.exponents) + 1
        self.weights = tuple(dyadic(x) for x in self.exponents)
        self.states = 0

    @lru_cache(None)
    def moments(self, a):
        if a >= self.k:
            return geometric_moments(a)
        tail = geometric_moments(self.k)
        return tuple(tail[r] + sum(self.weights[j - 1] * j ** r
                                  for j in range(a, self.k)) for r in range(3))

    @lru_cache(None)
    def cell_moments(self, a, b):
        return self.moments(a) if b is None else subtract(self.moments(a), self.moments(b))

    @lru_cache(None)
    def cell_error(self, a, b):
        return error(self.cell_moments(a, b))

    @lru_cache(None)
    def solve(self, a, q):
        self.states += 1
        if a >= self.k:
            cost, offsets = geometric_solution(q)
            return dyadic(a) * cost, tuple(tuple(a + x for x in path) for path in offsets)
        if q == 1:
            return error(self.moments(a)), ((a,),)
        best, paths = None, []
        # The first-cell theorem proves all optimal cuts satisfy a < b <= B.
        boundary = max(a, self.k) + 3
        for b in range(a + 1, boundary + 1):
            rest_cost, rest_paths = self.solve(b, q - 1)
            cost = self.cell_error(a, b) + rest_cost
            candidates = [(a,) + path for path in rest_paths]
            if best is None or cost < best:
                best, paths = cost, candidates
            elif cost == best:
                paths.extend(candidates)
        return best, tuple(paths)

    def centers(self, path):
        ends = path[1:] + (None,)
        result = []
        for a, b in zip(path, ends):
            mass, first, _ = self.cell_moments(a, b)
            result.append(first / mass)
        return tuple(result)

    def validate_path(self, path, cost):
        centers = self.centers(path)
        assigned = sum(error(self.cell_moments(a, b))
                       for a, b in zip(path, path[1:] + (None,)))
        require(assigned == cost, 'partition cost mismatch')
        for i, b in enumerate(path[1:]):
            midpoint = (centers[i] + centers[i + 1]) / 2
            require(b - 1 <= midpoint <= b, 'minimizer is not a nearest-cell partition')
        return centers

    def clear(self):
        # Instance-method caches otherwise retain completed distributions.
        self.solve.cache_clear()
        self.moments.cache_clear()
        self.cell_moments.cache_clear()
        self.cell_error.cache_clear()


def run(max_k):
    rows = []
    total_cases = total_paths = total_states = total_permutations = 0
    for k in range(2, max_k + 1):
        cases = paths_count = states = permutation_count = 0
        for perm in permutations(range(1, k)):
            distribution = Distribution(perm)
            require(distribution.moments(1)[0] == 1, 'probabilities do not sum to one')
            permutation_count += 1
            for n in (k + 1, k + 2, k + 4):
                cost, paths = distribution.solve(1, n)
                require(cost == dyadic(n - 3) / 3,
                        f'cost failed: k={k}, n={n}, permutation={perm}, cost={cost}')
                require(len(set(paths)) == len(paths), 'duplicate partition')
                for path in paths:
                    require(len(path) == n, 'wrong number of cells')
                    centers = distribution.validate_path(path, cost)
                    require(centers[:n - 3] == tuple(range(1, n - 2)),
                            f'prefix failed: k={k}, n={n}, permutation={perm}, centers={centers}')
                cases += 1
                paths_count += len(paths)
            states += distribution.states
            distribution.clear()
        row = dict(k=k, permutations=permutation_count, n=[k + 1, k + 2, k + 4],
                   cases=cases, optimal_partitions=paths_count, dp_states=states)
        rows.append(row)
        print(json.dumps(row, sort_keys=True))
        total_cases += cases
        total_paths += paths_count
        total_states += states
        total_permutations += permutation_count

    failures = []
    for k in range(5, max(9, max_k) + 1):
        perm = tuple(range(k - 1, 0, -1))
        distribution = Distribution(perm)
        cost, paths = distribution.solve(1, k)
        centers_list = [distribution.validate_path(path, cost) for path in paths]
        require(all(centers[:k - 3] != tuple(range(1, k - 2)) for centers in centers_list),
                f'reverse-prefix sharpness failed at k={k}')
        # Exact witness from the sharp family: merge 1,2, then k,k+1.
        witness = (1,) + tuple(range(3, k)) + (k, k + 2)
        witness_cost = sum(error(distribution.cell_moments(a, b))
                           for a, b in zip(witness, witness[1:] + (None,)))
        require(witness_cost == dyadic(k - 3) / 3, 'sharpness witness cost mismatch')
        require(cost <= witness_cost, 'optimum exceeds feasible witness')
        row = dict(k=k, n=k, prefix_exponents=perm, cost=str(cost),
                   optimal_partitions=len(paths), all_fail_claimed_prefix=True,
                   centers=[[str(x) for x in centers] for centers in centers_list])
        failures.append(row)
        print(json.dumps(row, sort_keys=True))
        total_states += distribution.states
        distribution.clear()
    summary = dict(status='PASS', permutations=total_permutations,
                   theorem_cases=total_cases, theorem_optimal_partitions=total_paths,
                   reverse_prefix_cases=len(failures), dp_states=total_states)
    print(json.dumps(summary, sort_keys=True))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-k', type=int, default=7, choices=range(2, 9))
    parser.add_argument('--self-test-failure', action='store_true',
                        help='exercise the nonzero verification-failure path without writing files')
    args = parser.parse_args()
    try:
        require(not args.self_test_failure, 'deliberate self-test failure')
        run(args.max_k)
    except CheckFailure as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
