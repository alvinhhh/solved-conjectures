#!/usr/bin/env python3
"""Exact, standalone finite verification of the four-class trade construction.

Default cases: h=1,...,10,16,27. Only the Python standard library is used.
All four-dimensional profiles are covered by exact weight slices; one coordinate
is eliminated by division. Explicit coalition lists certify individual balance.
"""

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction
import json
from math import gcd, lcm, prod
import platform
import sys
import time


class VerificationError(Exception):
    pass


def need(condition, message):
    if not condition:
        raise VerificationError(message)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@dataclass(frozen=True)
class Game:
    h: int
    sizes: tuple
    weights: tuple
    quota: int
    names: tuple
    profiles: tuple
    winning_ties: frozenset


def build(h):
    need(type(h) is int and h >= 1, 'h must be a positive integer')
    a = (h + 1) * (2 * h + 1)
    b = (h + 1) ** 2
    c = 1 + h - h * h
    d = 2 * h * h + 6 * h + 3
    sizes = (h, h + 1, 2 * h + 1, h + 3)
    weights = (d, a, b, abs(c))
    triples = ((0, 0, 0), (1, 1, h), (1, 0, 0), (0, 1, 0), (0, 0, 1))
    profiles = tuple(to_profile(h, x, y, z) for x, y, z in triples)
    return Game(h, sizes, weights, dot(weights, profiles[0]),
                ('A', 'E', 'B', 'C', 'D'), profiles, frozenset(profiles[:2]))


def to_profile(h, x, y, z):
    u = z + x - h * y
    v = z - h * x + (h + 1) * y
    s = z - (h + 1) * (x + y)
    return (h - z, h + u, h + v, h + 2 + s if h == 1 else 1 - s)


def valid_profile(game, p):
    return (len(p) == 4 and all(type(x) is int and 0 <= x <= n
                              for x, n in zip(p, game.sizes)))


def winning(game, p):
    need(valid_profile(game, p), 'profile outside the integer box')
    score = dot(game.weights, p)
    if score != game.quota:
        return score > game.quota
    need(p in game.profiles, 'unlisted quota profile')
    return p in game.winning_ties


def box_check(game):
    h = game.h
    a, b, c, d = ((h + 1) * (2 * h + 1), (h + 1) ** 2,
                  1 + h - h * h, 2 * h * h + 6 * h + 3)
    need(c != 0 and gcd(c, b) == 1, 'lattice saturation condition failed')
    need(a - h * b - (h + 1) * c == 0, 'x coefficient failed')
    need(-h * a + (h + 1) * b - (h + 1) * c == 0, 'y coefficient failed')
    need(a + b + c == d, 'z coefficient failed')
    triples = set()
    box_profiles = set()
    for z in range(h + 1):
        for u in range(-h, 2):
            for v in range(-h, h + 2):
                s, remainder = divmod(d * z - a * u - b * v, c)
                if remainder or not -h - 2 <= s <= 1:
                    continue
                y = Fraction(h * (u - z) + v - z, c)
                x = u - z + h * y
                need(y.denominator == 1 and x.denominator == 1,
                     'nonintegral preimage of an integer box tie')
                x, y = int(x), int(y)
                need(b * y == z - s - (h + 1) * (u - z),
                     'second integrality identity failed')
                need(s == z - (h + 1) * (x + y), 'inverse map failed')
                triples.add((x, y, z))
                box_profiles.add(to_profile(h, x, y, z))
    expected = {(0, 0, 0), (1, 1, h), (1, 0, 0), (0, 1, 0), (0, 0, 1)}
    need(triples == expected, 'box classification has missing or extra ties')
    need(box_profiles == set(game.profiles), 'box/profile tie maps disagree')


def profile_check(game):
    n1, n2, n3, n4 = game.sizes
    w1, w2, w3, w4 = game.weights
    need(all(n > 0 for n in game.sizes), 'empty class')
    need(w1 > w2 > w3 > w4 > 0, 'prices are not strictly ordered')
    need(0 < game.quota < dot(game.weights, game.sizes), 'invalid quota')
    need(len(set(game.profiles)) == 5, 'tie rows are not distinct')
    need(game.winning_ties == frozenset(game.profiles[:2]), 'wrong tie decisions')
    need(all(valid_profile(game, p) for p in game.profiles), 'invalid tie row')
    need(all(dot(game.weights, p) == game.quota for p in game.profiles),
         'listed row is not at quota')
    # cuts[i,j,k] is the smallest winning fourth coordinate, or n4+1.
    # For each prefix, division accounts for every fourth coordinate exactly.
    cuts = []
    observed_ties = set()
    below = above = tied = wins = 0
    for i in range(n1 + 1):
        for j in range(n2 + 1):
            base = w1 * i + w2 * j
            for k in range(n3 + 1):
                q, remainder = divmod(game.quota - base - w3 * k, w4)
                is_tie = remainder == 0 and 0 <= q <= n4
                tie_win = False
                if is_tie:
                    p = (i, j, k, q)
                    observed_ties.add(p)
                    need(p in game.profiles, 'unexpected quota profile')
                    tie_win = p in game.winning_ties
                count_below = min(n4 + 1, max(0, q + (remainder != 0)))
                count_above = n4 + 1 - count_below - is_tie
                below += count_below
                above += count_above
                tied += is_tie
                wins += count_above + tie_win
                cut = min(n4 + 1, max(0, q + (not tie_win)))
                need(n4 + 1 - cut == count_above + tie_win,
                     'slice classification disagrees with weight counts')
                cuts.append(cut)
    need(observed_ties == set(game.profiles), 'missing quota profile')
    volume = prod(n + 1 for n in game.sizes)
    need(below + above + tied == volume, 'profile coverage failed')
    stride1, stride2 = (n2 + 1) * (n3 + 1), n3 + 1
    addition_checks = shift_checks = 0
    index = 0
    for i in range(n1 + 1):
        for j in range(n2 + 1):
            for k in range(n3 + 1):
                cut = cuts[index]
                # All additions in coordinates 1,2,3; coordinate 4 is a suffix.
                for coordinate, value, limit, stride in (
                        (0, i, n1, stride1), (1, j, n2, stride2), (2, k, n3, 1)):
                    if value < limit:
                        need(cuts[index + stride] <= cut,
                             'addition destroys a winner at coordinate %d' % coordinate)
                        addition_checks += 1
                # The three higher-class shifts entirely within the prefix.
                if i < n1 and j > 0:
                    need(cuts[index + stride1 - stride2] <= cut, '2 to 1 shift fails')
                    shift_checks += 1
                if i < n1 and k > 0:
                    need(cuts[index + stride1 - 1] <= cut, '3 to 1 shift fails')
                    shift_checks += 1
                if j < n2 and k > 0:
                    need(cuts[index + stride2 - 1] <= cut, '3 to 2 shift fails')
                    shift_checks += 1
                # From class 4: eligible winning fourth coordinates form a suffix.
                if cut <= n4:
                    first_eligible = max(1, cut)
                    for value, limit, stride in ((i, n1, stride1),
                                                 (j, n2, stride2), (k, n3, 1)):
                        if value < limit:
                            need(cuts[index + stride] <= first_eligible - 1,
                                 'class 4 upgrade destroys a winner')
                            shift_checks += 1
                index += 1
    need(not winning(game, (0, 0, 0, 0)) and winning(game, game.sizes),
         'empty/grand coalition decision failed')
    return {'profiles_covered': volume, 'prefixes_examined': len(cuts),
            'below_quota': below, 'above_quota': above, 'ties': tied,
            'winning_profiles': wins, 'losing_profiles': volume - wins,
            'addition_slice_checks': addition_checks, 'upgrade_slice_checks': shift_checks}


def primitive_kernel(game):
    signs = (1, 1, -1, -1, -1)
    matrix = [[Fraction(signs[j] * game.profiles[j][i]) for j in range(5)]
              for i in range(4)]
    matrix.append(list(map(Fraction, signs)))
    original = [row[:] for row in matrix]
    pivots = []
    row = 0
    for col in range(5):
        found = next((r for r in range(row, 5) if matrix[r][col]), None)
        if found is None:
            continue
        matrix[row], matrix[found] = matrix[found], matrix[row]
        divisor = matrix[row][col]
        matrix[row] = [x / divisor for x in matrix[row]]
        for r in range(5):
            if r != row and matrix[r][col]:
                factor = matrix[r][col]
                matrix[r] = [x - factor * y for x, y in zip(matrix[r], matrix[row])]
        pivots.append(col)
        row += 1
    free = [j for j in range(5) if j not in pivots]
    need(len(free) == 1, 'trade kernel is not one dimensional')
    vector = [Fraction(0) for _ in range(5)]
    vector[free[0]] = Fraction(1)
    for r, col in enumerate(pivots):
        vector[col] = -matrix[r][free[0]]
    denominator = lcm(*(x.denominator for x in vector))
    integers = [int(x * denominator) for x in vector]
    divisor = gcd(*integers)
    integers = [x // divisor for x in integers]
    if next(x for x in integers if x) < 0:
        integers = [-x for x in integers]
    need(all(x > 0 for x in integers), 'primitive trade has a nonpositive count')
    need(all(dot(r, integers) == 0 for r in original), 'kernel residual failed')
    need(integers == [game.h + 1, 1, 1, 1, game.h], 'wrong primitive trade')
    need(integers[1] == 1, 'primitive E coefficient is not one')
    need(sum(integers[:2]) == game.h + 2 == sum(integers[2:]), 'wrong trade length')
    return integers


def class_offsets(sizes):
    out = [0]
    for n in sizes:
        out.append(out[-1] + n)
    return out


def coalition_profile(game, coalition):
    need(len(coalition) == len(set(coalition)), 'repeated voter within a coalition')
    offsets = class_offsets(game.sizes)
    need(all(type(v) is int and 0 <= v < offsets[-1] for v in coalition),
         'invalid voter label')
    return tuple(sum(offsets[i] <= v < offsets[i + 1] for v in coalition)
                 for i in range(4))


def cyclic_side(game, profiles):
    offsets = class_offsets(game.sizes)
    cursor = [0, 0, 0, 0]
    coalitions = []
    for p in profiles:
        need(valid_profile(game, p), 'invalid cyclic profile')
        coalition = []
        for i, count in enumerate(p):
            coalition.extend(offsets[i] + (cursor[i] + t) % game.sizes[i]
                             for t in range(count))
            cursor[i] += count
        need(coalition_profile(game, coalition) == p, 'cyclic profile mismatch')
        coalitions.append(coalition)
    return coalitions


def check_trade(game, pre, post):
    need(len(pre) == len(post) and len(pre) > 0, 'unequal or empty trade sides')
    counts = [[0] * sum(game.sizes) for _ in range(2)]
    for side, coalitions in enumerate((pre, post)):
        for coalition in coalitions:
            p = coalition_profile(game, coalition)
            need(winning(game, p) == (side == 0), 'wrong coalition decision in trade')
            for voter in coalition:
                counts[side][voter] += 1
    need(counts[0] == counts[1], 'individual voter incidences do not balance')
    return counts


def strict_types(game):
    a = game.profiles[0]
    offsets = class_offsets(game.sizes)
    base = [offsets[i] + j for i in range(4) for j in range(a[i])]
    need(winning(game, coalition_profile(game, base)), 'A is not winning')
    witnesses = []
    for high in range(3):
        for low in range(high + 1, 4):
            need(a[high] > 0 and a[low] < game.sizes[low], 'infeasible strict witness')
            removed, added = offsets[high], offsets[low] + a[low]
            context = [v for v in base if v != removed]
            need(removed not in context and added not in context, 'invalid witness context')
            down = context + [added]
            need(not winning(game, coalition_profile(game, down)), 'merged desirability classes')
            witnesses.append({'higher': high + 1, 'lower': low + 1,
                              'down_profile': coalition_profile(game, down)})
    for i in range(4):
        without = [v for v in base if v != offsets[i]]
        need(len(without) == len(base) - 1, 'A has no representative in a class')
        need(not winning(game, coalition_profile(game, without)), 'pivotal witness failed')
    return witnesses


def rejected(label, action):
    try:
        action()
    except VerificationError:
        return label
    raise VerificationError('invalid test accepted: ' + label)


def rejection_checks():
    game = build(2)
    a, e, b, c, d = game.profiles
    pre = cyclic_side(game, [a] * 3 + [e])
    post = cyclic_side(game, [b, c, d, d])
    duplicate = [coalition[:] for coalition in pre]
    duplicate[0].append(duplicate[0][0])
    unbalanced = [coalition[:] for coalition in post]
    offsets = class_offsets(game.sizes)
    # Relabel every class-3 voter on only one side. Profiles/decisions survive,
    # but the total number 11 is not divisible by the class size 5.
    for coalition in unbalanced:
        for j, voter in enumerate(coalition):
            if offsets[2] <= voter < offsets[3]:
                coalition[j] = offsets[2] + (voter - offsets[2] + 1) % game.sizes[2]
    wrong_prices = replace(game, weights=(game.weights[0], game.weights[1],
                                          game.weights[2], -game.weights[3]))
    merged_prices = replace(game, weights=(game.weights[0], game.weights[1],
                                           game.weights[1], game.weights[3]))
    perturbed_weights = game.weights[:-1] + (game.weights[-1] + 1,)
    perturbed = replace(game, weights=perturbed_weights, quota=dot(perturbed_weights, a))
    tests = [('zero h', lambda: build(0)),
             ('nonintegral h', lambda: build(Fraction(3, 2))),
             ('boolean h', lambda: build(True)),
             ('wrong sign on c', lambda: profile_check(wrong_prices)),
             ('equal adjacent prices', lambda: profile_check(merged_prices)),
             ('perturbed positive price', lambda: profile_check(perturbed)),
             ('missing tie row', lambda: profile_check(replace(game, profiles=game.profiles[:-1]))),
             ('extra tie row', lambda: profile_check(replace(game, profiles=game.profiles + ((0, 0, 0, 0),)))),
             ('changed tie decision', lambda: profile_check(replace(game, winning_ties=frozenset((a,))))),
             ('out of bounds profile', lambda: winning(game, (3, 0, 0, 0))),
             ('shortened trade', lambda: check_trade(game, pre[:-1], post)),
             ('duplicate voter', lambda: check_trade(game, duplicate, post)),
             ('unbalanced labeled trade', lambda: check_trade(game, pre, unbalanced)),
             ('reversed trade decisions', lambda: check_trade(game, post, pre))]
    return [rejected(label, action) for label, action in tests]


def run_case(h):
    game = build(h)
    need(sum(game.sizes) == 5 * (h + 1), 'voter count failed')
    box_check(game)
    coverage = profile_check(game)
    kernel = primitive_kernel(game)
    witnesses = strict_types(game)
    a, e, b, c, d = game.profiles
    pre = cyclic_side(game, [a] * (h + 1) + [e])
    post = cyclic_side(game, [b, c] + [d] * h)
    voter_counts = check_trade(game, pre, post)
    # Repetition witnesses every tested positive multiple without rerouting labels.
    for multiple in (2, 3):
        check_trade(game, pre * multiple, post * multiple)
    return {'h': h, 'k': h + 1, 'sizes': game.sizes, 'weights': game.weights,
            'quota': game.quota, 'tie_names': game.names, 'tie_profiles': game.profiles,
            'primitive_counts_A_E_B_C_D': kernel, 'shortest_trade': h + 2,
            'strict_pair_witnesses': witnesses,
            'cyclic_trade': {'winning_coalitions': pre, 'losing_coalitions': post,
                             'winning_individual_counts': voter_counts[0],
                             'losing_individual_counts': voter_counts[1]},
            **coverage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--h', type=int, nargs='+', default=list(range(1, 11)) + [16, 27])
    args = parser.parse_args()
    wall, cpu = time.perf_counter(), time.process_time()
    cases = [run_case(h) for h in args.h]
    negatives = rejection_checks()
    result = {'status': 'PASS', 'python': platform.python_version(),
              'optimization': sys.flags.optimize, 'dont_write_bytecode': sys.dont_write_bytecode,
              'cases': cases, 'rejections': negatives,
              'profiles_covered': sum(c['profiles_covered'] for c in cases),
              'cpu_seconds': time.process_time() - cpu,
              'wall_seconds': time.perf_counter() - wall,
              'scope': 'Finite exact evidence; the all-parameter conclusion also needs the written proof.'}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    try:
        main()
    except VerificationError as error:
        print('FAIL: ' + str(error), file=sys.stderr)
        sys.exit(1)
