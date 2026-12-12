#!/usr/bin/env python3
"""Exact finite checks for the uniform Shapley--Shubik approximation bound.

Run with Python 3.10 or later. Only the standard library is needed. All
calculations use integers and fractions. The examples are deterministic and
cover finitely many parameter choices. The general result is proved separately.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, lcm
import sys


class VerificationError(Exception):
    """An exact check failed."""


COUNTS = Counter()


def require(condition, message):
    """Unlike assert, this guard remains active under python -O."""
    if not condition:
        raise VerificationError(message)
    COUNTS["checks"] += 1


def equal_vectors(left, right, message):
    require(len(left) == len(right), message + ": length")
    for i, (x, y) in enumerate(zip(left, right)):
        require(x == y, f"{message}: entry {i}: {x} != {y}")


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def subset_sums(weights):
    sums = [F(0)] * (1 << len(weights))
    for mask in range(1, len(sums)):
        bit = mask & -mask
        sums[mask] = sums[mask ^ bit] + weights[bit.bit_length() - 1]
    return sums


def winning(weight, quota, strict):
    return weight > quota if strict else weight >= quota


def order_pivots(weights, order, numerator, denominator):
    """Scan an order directly, without marginal-contribution formulas."""
    running = 0
    weak = strict = None
    for label in order:
        running += weights[label]
        value = running * denominator
        if weak is None and value >= numerator:
            weak = label
        if value > numerator:
            strict = label
            break
    if weak is None or strict is None:
        raise VerificationError("an order has no pivot")
    return weak, strict


def labelled_permutations(weights, quota):
    """Enumerate permutations of labels, including equal and zero weights."""
    total = sum(weights)
    target = quota.numerator * total
    dual_target = (quota.denominator - quota.numerator) * total
    counts = [[0] * len(weights) for _ in range(2)]
    for order in permutations(range(len(weights))):
        weak, strict = order_pivots(weights, order, target, quota.denominator)
        rev_weak, rev_strict = order_pivots(
            weights, reversed(order), dual_target, quota.denominator
        )
        require(weak == rev_strict, "weak/strict per-order reversal")
        require(strict == rev_weak, "strict/weak per-order reversal")
        counts[0][weak] += 1
        counts[1][strict] += 1
        COUNTS["labelled_orders"] += 1
    return tuple(tuple(F(c, factorial(len(weights))) for c in row) for row in counts)


def predecessor_indices(weights, quota):
    """Count predecessor sets and the orders realizing each set."""
    n = len(weights)
    total = sum(weights)
    target = quota.numerator * total
    denominator = quota.denominator
    fac = [factorial(j) for j in range(n + 1)]
    result = [[0] * n for _ in range(2)]
    for label in range(n):
        others = [j for j in range(n) if j != label]
        for mask in range(1 << (n - 1)):
            before = sum(weights[j] for b, j in enumerate(others) if mask >> b & 1)
            after = before + weights[label]
            size = mask.bit_count()
            orders = fac[size] * fac[n - 1 - size]
            if before * denominator < target <= after * denominator:
                result[0][label] += orders
            if before * denominator <= target < after * denominator:
                result[1][label] += orders
            COUNTS["predecessor_sets"] += 1
    return tuple(tuple(F(c, fac[n]) for c in row) for row in result)


def pair_identity(weights, quota, phi, strict):
    n = len(weights)
    for high in range(n):
        for low in range(high):
            others = [j for j in range(n) if j not in (high, low)]
            count = 0
            for mask in range(1 << (n - 2)):
                before = sum(weights[j] for b, j in enumerate(others) if mask >> b & 1)
                size = mask.bit_count()
                diff = int(winning(F(before + weights[high], sum(weights)), quota, strict))
                diff -= int(winning(F(before + weights[low], sum(weights)), quota, strict))
                count += diff * factorial(size) * factorial(n - 2 - size)
            require(phi[high] - phi[low] == F(count, factorial(n - 1)),
                    "two-voter comparison identity")
            COUNTS["pair_identities"] += 1


def check_small_games():
    games = []
    for n in range(1, 6):
        games.extend(w for w in combinations_with_replacement(range(4), n) if sum(w))
    games.extend(((0, 0, 1, 1, 2, 3), (0, 1, 1, 1, 3, 4), (0, 0, 0, 1, 1, 2, 2)))
    for weights in games:
        total = sum(weights)
        for j in range(1, 2 * total):
            quota = F(j, 2 * total)
            actual = labelled_permutations(weights, quota)
            expected = predecessor_indices(weights, quota)
            dual = predecessor_indices(weights, 1 - quota)
            for strict in (False, True):
                phi = actual[int(strict)]
                equal_vectors(phi, expected[int(strict)], "orders versus predecessors")
                equal_vectors(phi, dual[1 - int(strict)], "index reversal")
                require(sum(phi) == 1, "pivot probabilities sum to one")
                require(sum(abs(p - F(w, total)) for p, w in zip(phi, weights)) <= 2,
                        "distance at most two")
                for i, w in enumerate(weights):
                    require(phi[i] >= 0, "nonnegative pivot probability")
                    if not w:
                        require(phi[i] == 0, "zero-weight label is null")
                    for h in range(i):
                        if w == weights[h]:
                            require(phi[i] == phi[h], "equal-weight symmetry")
                pair_identity(weights, quota, phi, strict)
                if j in (1, total, 2 * total - 1):
                    distinct = tuple(sorted(set(weights)))
                    sizes = tuple(weights.count(w) for w in distinct)
                    grouped = class_indices(tuple(F(w, total) for w in distinct), sizes, quota, strict)
                    equal_vectors(grouped, tuple(phi[weights.index(w)] for w in distinct),
                                  "class counts versus labelled permutations")
                    COUNTS["class_permutation_crosschecks"] += 1
            COUNTS["small_quota_cases"] += 1
        COUNTS["small_games"] += 1


def delta(values, label):
    bit = 1 << label
    return [values[mask | bit] - values[mask & ~bit] for mask in range(len(values))]


def directional(values, labels):
    out = [F(0)] * len(values)
    for label in labels:
        out = [x + y for x, y in zip(out, delta(values, label))]
    return out


def vector_sum(vectors, size):
    out = [F(0)] * size
    for vector in vectors:
        out = [x + y for x, y in zip(out, vector)]
    return out


def poly_mul(left, right):
    out = [F(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return out


def poly_value(coefficients, x):
    value = F(0)
    for c in reversed(coefficients):
        value = value * x + c
    return value


def poly_integral(coefficients, lo, hi):
    return sum((c * (hi ** (j + 1) - lo ** (j + 1)) / (j + 1)
                for j, c in enumerate(coefficients)), F(0))


def expectation(values, coordinates):
    result = F(0)
    for mask, value in enumerate(values):
        probability = F(1)
        for i, x in enumerate(coordinates):
            probability *= x if mask >> i & 1 else 1 - x
        result += probability * value
    return result


class BernoulliLine:
    """Exact polynomial expectation on x_i = p + a_i."""

    def __init__(self, shifts):
        self.shifts = tuple(shifts)
        self.basis = []
        for mask in range(1 << len(shifts)):
            coefficients = [F(1)]
            for i, shift in enumerate(shifts):
                factor = [shift, F(1)] if mask >> i & 1 else [1 - shift, F(-1)]
                coefficients = poly_mul(coefficients, factor)
            self.basis.append(coefficients)

    def polynomial(self, values):
        require(len(values) == len(self.basis), "polynomial expectation vector size")
        result = [F(0)] * (len(self.shifts) + 1)
        for value, basis in zip(values, self.basis):
            for j, coefficient in enumerate(basis):
                result[j] += value * coefficient
        return result

    def integral(self, values, lo, hi):
        return poly_integral(self.polynomial(values), lo, hi)

    def hat(self, values, quota, derivative=False):
        coefficients = self.polynomial(values)
        knots = (quota / 2, 3 * quota / 4, 5 * quota / 4, 3 * quota / 2)
        factors = ([4 / quota], [F(0)], [-4 / quota]) if derivative else (
            [F(-2), 4 / quota], [F(1)], [F(6), -4 / quota]
        )
        return sum((poly_integral(poly_mul(coefficients, factor), lo, hi)
                    for lo, hi, factor in zip(knots, knots[1:], factors)), F(0))


def game_vectors(weights, quota, strict):
    sums = subset_sums(weights)
    v = [F(int(winning(s, quota, strict))) for s in sums]
    hinge = [max(s - quota, F(0)) for s in sums]
    jumps = [delta(v, i) for i in range(len(weights))]
    residuals = [[weights[i] * x - y for x, y in zip(v, delta(hinge, i))]
                 for i in range(len(weights))]
    return v, hinge, jumps, residuals


def check_finite_differences_and_integrals():
    for raw in ((1, 1, 2), (0, 1, 1, 2), (0, 0, 1, 2, 3), (1, 2, 3, 5)):
        weights = tuple(F(w, sum(raw)) for w in raw)
        n = len(weights)
        full = tuple(range(n))
        sets = sorted(set(((), full, tuple(range(0, n, 2)), tuple(range(1, n, 2)),
                           tuple(range(n // 2)), tuple(range(n // 2, n)))
                          + tuple((i,) for i in range(n))))
        for quota in (F(1, 2), F(1, 3), F(2, 5)):
            phis = predecessor_indices(raw, quota)
            for strict in (False, True):
                v, hinge, jumps, residuals = game_vectors(weights, quota, strict)
                size = len(v)
                js = {a: vector_sum((jumps[i] for i in a), size) for a in sets}
                rs = {a: vector_sum((residuals[i] for i in a), size) for a in sets}
                masses = {a: sum((weights[i] for i in a), F(0)) for a in sets}
                for a in sets:
                    d = max((weights[i] for i in a), default=F(0))
                    for r, jump in zip(rs[a], js[a]):
                        require(jump >= 0 and abs(r) <= d * jump, "residual bound (1)")
                    for b in sets:
                        left = [masses[b] * x - masses[a] * y for x, y in zip(js[a], js[b])]
                        right = [x - y for x, y in zip(directional(rs[b], a), directional(rs[a], b))]
                        equal_vectors(left, right, "commuting finite differences (2)")
                for shifts in ((F(0),) * n, tuple(((-1) ** i) * quota / 128 for i in full)):
                    line = BernoulliLine(shifts)
                    for values in (v, hinge, rs[full]):
                        polynomial = line.polynomial(values)
                        deriv = [j * polynomial[j] for j in range(1, len(polynomial))] + [F(0)]
                        equal_vectors(deriv, line.polynomial(directional(values, full)),
                                      "derivative on a shifted line (3)")
                        for p in (quota / 2, quota, 3 * quota / 2):
                            x = tuple(p + a for a in shifts)
                            require(poly_value(polynomial, p) == expectation(values, x),
                                    "polynomial versus direct expectation")
                    total_jump = js[full]
                    integral = line.integral(total_jump, quota / 2, 3 * quota / 2)
                    require(0 <= line.hat(total_jump, quota) <= integral <= 1,
                            "shifted total pivot mass")
                    for a in sets:
                        d = max((weights[i] for i in a), default=F(0))
                        lhs = line.hat(directional(rs[a], full), quota)
                        rhs = line.hat(rs[a], quota, derivative=True)
                        require(lhs == -rhs, "piecewise integration by parts (5)")
                        require(abs(lhs) <= 4 * d / quota, "integrated residual bound (5)")
                unshifted = BernoulliLine((F(0),) * n)
                phi = phis[int(strict)]
                p_mass = [unshifted.hat(jump, quota) for jump in jumps]
                for i, jump in enumerate(jumps):
                    require(unshifted.integral(jump, F(0), F(1)) == phi[i],
                            "integral versus predecessor pivot probability")
                    require(0 <= p_mass[i] <= phi[i], "omitted pivot measure is nonnegative")
                lower_tail = expectation(v, (3 * quota / 4,) * n)
                upper_tail = 1 - expectation(v, (5 * quota / 4,) * n)
                cap = max(weights)
                require(1 - sum(p_mass) <= lower_tail + upper_tail, "omitted mass first bound (4)")
                require(lower_tail <= 12 * cap / quota, "lower second-moment bound (4)")
                require(upper_tail <= 20 * cap / quota, "upper second-moment bound (4)")
                require(lower_tail + upper_tail <= 32 * cap / quota, "omitted mass bound (4)")
                sums = subset_sums(weights)
                for p in (3 * quota / 4, 5 * quota / 4):
                    mean = expectation(sums, (p,) * n)
                    variance = expectation([(s - p) ** 2 for s in sums], (p,) * n)
                    require(mean == p, "coalition mean")
                    require(variance == p * (1 - p) * sum(w * w for w in weights),
                            "coalition variance")
                    require(variance <= p * cap, "variance weight-cap bound")
                COUNTS["finite_difference_profiles"] += 1
    for n in range(1, 17):
        for j in range(n):
            coefficients = poly_mul([F(0)] * j + [F(1)], [F(1)])
            for _ in range(n - 1 - j):
                coefficients = poly_mul(coefficients, [F(1), F(-1)])
            require(poly_integral(coefficients, F(0), F(1)) == F(factorial(j) * factorial(n - 1 - j), factorial(n)),
                    "beta integral coefficient")
            COUNTS["beta_integrals"] += 1


def check_product_and_score():
    alphabet = tuple(F(j, 24) for j in (-4, -2, -1, 0, 1, 2, 4))
    families = (ys for n in range(5) for ys in product(alphabet, repeat=n))
    for ys in families:
        total = sum((y - F(6, 5) * y * y for y in ys), F(0))
        value = F(1)
        for y in ys:
            value *= 1 + y
        require(value >= 1 + total, "finite product estimate (6)")
        if ys:
            require(any(y * total >= 0 for y in ys), "product induction removable factor")
            for y in ys:
                removed = total - y + F(6, 5) * y * y
                require((1 + y) * (1 + removed) - (1 + total)
                        == y * total + y * y * (1 + 6 * y) / 5,
                        "product induction algebra")
        COUNTS["product_families"] += 1
    for quota in (F(1, 2), F(1, 3), F(1, 17)):
        for t in (F(1, 256), F(1, 512), F(1, 4096)):
            lam = quota * t / 4
            d = quota * t * t
            for p in (quota / 2, 3 * quota / 4, quota, 5 * quota / 4, 3 * quota / 2):
                u, vstar = 1 / (p - quota / 64), 1 / (1 - p - quota / 64)
                require((p - quota / 64) * (1 - p - quota / 64) >= quota / 3,
                        "score denominator bound")
                require(u >= 1 and vstar >= 1 and u * vstar <= 3 / quota
                        and abs(u - vstar) <= 3 / quota, "score interval bounds")
                shifts = (-quota / 64, F(0), quota / 64, quota / 128)
                x = tuple(p + a for a in shifts)
                for labels in ((0,), (0, 2), (0, 1, 2, 3)):
                    require(d * len(labels) <= 4, "score cardinality hypothesis")
                    for mask in range(1 << len(x)):
                        scores = tuple(1 / x[i] if mask >> i & 1 else -1 / (1 - x[i]) for i in labels)
                        score = sum(scores, F(0))
                        squares = sum((z * z for z in scores), F(0))
                        for z in scores:
                            require(-vstar <= z <= u and z * z <= (u - vstar) * z + u * vstar,
                                    "score quadratic bound")
                            require(abs(lam * z) <= 3 * t / 4 <= F(1, 6), "product estimate range")
                        require(lam * lam * squares <= 3 * t * lam * abs(score) / 4 + F(3, 4),
                                "summed score bound")
                        products = []
                        for sign in (-1, 1):
                            value = F(1)
                            ratio = F(1)
                            for i, z in zip(labels, scores):
                                value *= 1 + sign * lam * z
                                shifted = x[i] + sign * lam
                                require(0 < shifted < 1, "shifted score probability is admissible")
                                ratio *= shifted / x[i] if mask >> i & 1 else (1 - shifted) / (1 - x[i])
                            require(value == ratio and value >= 0, "likelihood product identity")
                            products.append(value)
                        chosen = products[1 if score >= 0 else 0]
                        lower = 1 - F(6, 5) * lam * lam * squares + lam * abs(score)
                        require(chosen >= lower >= F(9, 10) * lam * abs(score),
                                "chosen likelihood lower bound")
                        require(sum(products) >= F(9, 10) * lam * abs(score), "score estimate (7)")
                        COUNTS["score_configurations"] += 1


def check_shifted_comparison():
    for quota in (F(1, 2), F(1, 3), F(1, 17)):
        for t in (F(1, 256), F(1, 1024)):
            d, lam = quota * t * t, quota * t / 4
            weights = (d, d / 2, d / 4, F(0), quota - 3 * d / 4, 1 - quota - d)
            n = len(weights)
            full = tuple(range(n))
            tail = tuple(i for i, w in enumerate(weights) if w <= d)
            next_tail = tuple(i for i in tail if weights[i] <= d / 4)
            band = tuple(i for i in tail if i not in next_tail)
            large = tuple(i for i in full if i not in tail)
            require(sum(weights) == 1 and min(weights) >= 0, "local comparison electorate")
            require(d * len(large) <= 4 and d * len(band) <= 4, "band cardinality bounds")
            for strict in (False, True):
                _, _, jumps, residuals = game_vectors(weights, quota, strict)
                size = 1 << n
                j_tail = vector_sum((jumps[i] for i in tail), size)
                r_tail = vector_sum((residuals[i] for i in tail), size)
                for shifts in ((F(0),) * n, tuple(((-1) ** i) * lam for i in full)):
                    require(max(abs(a) for a in shifts) <= quota * t / 4, "inner shift cube")
                    line = BernoulliLine(shifts)
                    for labels in (band, large, (0,), ()):
                        derivative = directional(r_tail, labels)
                        x = tuple(quota + a for a in shifts)
                        scored = []
                        for mask, value in enumerate(r_tail):
                            score = sum((1 / x[i] if mask >> i & 1 else -1 / (1 - x[i])
                                         for i in labels), F(0))
                            scored.append(score * value)
                        require(expectation(derivative, x) == expectation(scored, x),
                                "score identity, including overlapping labels")
                        masses = []
                        for sign in (-1, 1):
                            shifted = tuple(a + (sign * lam if i in labels else 0) for i, a in enumerate(shifts))
                            require(max(abs(a) for a in shifted) <= quota * t / 2 <= quota / 64,
                                    "outer shift cube")
                            shifted_line = BernoulliLine(shifted)
                            mass = shifted_line.hat(j_tail, quota)
                            require(0 <= mass <= 1, "shifted tail pivot mass")
                            masses.append(mass)
                        lhs = abs(line.hat(derivative, quota))
                        require(lhs <= 10 * d * sum(masses) / (9 * lam), "integrated score estimate")
                        require(lhs <= 9 * t * max(masses), "shifted residual estimate (8)")
                        COUNTS["shifted_residual_cases"] += 1
                    w_tail = sum(weights[i] for i in tail)
                    p_tail = line.hat(j_tail, quota)
                    for mask in range(1 << len(band)):
                        a = tuple(i for j, i in enumerate(band) if mask >> j & 1)
                        j_a = vector_sum((jumps[i] for i in a), size)
                        r_a = vector_sum((residuals[i] for i in a), size)
                        lhs = w_tail * line.hat(j_a, quota) - sum((weights[i] for i in a), F(0)) * p_tail
                        terms = (line.hat(directional(r_tail, a), quota),
                                 -line.hat(directional(r_a, full), quota),
                                 line.hat(directional(r_a, large), quota))
                        require(lhs == sum(terms), "band comparison decomposition")
                        require(abs(terms[0]) <= 9 * t and abs(terms[2]) <= 9 * t,
                                "band shifted terms with M=1")
                        require(abs(terms[1]) <= 4 * t * t, "band unshifted term")
                        require(abs(lhs) <= 18 * t + 4 * t * t, "one-scale comparison (9), M=1")
                        COUNTS["band_comparisons"] += 1


def check_scalar_bounds():
    for theta in (F(1, 256), F(1, 512), F(1, 65536)):
        require(2 * (240 * theta + 32 * theta * theta) <= 512 * theta,
                "final upper constant")
        for depth in range(9):
            t = theta / 2 ** depth
            require(sum((theta / 2 ** j for j in range(depth + 1)), F(0)) <= 2 * theta,
                    "geometric sum of scales")
            for w in (81 * theta, 100 * theta, F(1, 2), F(1)):
                require(w > 80 * theta, "continuing mass hypothesis")
                cap = w + 80 * (theta - t)
                require(cap <= 2 * w, "remaining mass at a continuing scale")
                require(36 * t + 4 * t * t / w <= 40 * t, "band error (11)")
                for fraction in (F(0), F(1, 7), F(1, 2), F(1)):
                    w_next = w * fraction
                    require(fraction * cap + 40 * t <= w_next + 80 * (theta - t / 2),
                            "remaining mass induction (10)")
            for w in (F(0), theta, 80 * theta):
                require(w + 80 * (theta - t) <= 160 * theta, "terminal mass bound")
            COUNTS["scalar_scale_cases"] += 1
    for alpha in (F(0), F(1, 7), F(1, 2), F(1)):
        for bc, bd in product((F(-1), F(0), F(1)), repeat=2):
            require(bc - alpha * (bc + bd) == (1 - alpha) * bc - alpha * bd,
                    "telescoping band identity")
            require(abs((1 - alpha) * bc - alpha * bd) <= 1, "convex band error bound")


def central_probability(a, k):
    return F(comb(a, k) ** 2, comb(2 * a, 2 * k))


def check_central_probabilities():
    b = [F(comb(2 * j, j), 4 ** j) for j in range(257)]
    require(b[1] == F(1, 2), "central binomial base")
    for j in range(1, 256):
        require(b[j + 1] / b[j] == F(2 * j + 1, 2 * j + 2), "central binomial recurrence")
        require(4 * (j + 1) * b[j + 1] ** 2 - 4 * j * b[j] ** 2 == b[j] ** 2 / (j + 1),
                "central binomial squared increment")
        require(0 < b[j + 1] <= b[j] and 4 * j * b[j] ** 2 >= 1,
                "central binomial lower bound")
        COUNTS["central_recurrences"] += 1
    for a in range(2, 81):
        for k in range(1, a):
            p = central_probability(a, k)
            require(p == b[k] * b[a - k] / b[a], "hypergeometric central identity")
            require(p >= b[k] and 4 * k * p * p >= 1, "central probability lower bound")
            COUNTS["central_probabilities"] += 1


def construction(quota, cap):
    mu = min(quota, 1 - quota)
    gamma = min(cap, F(1, 4))
    reduced = mu / (1 - gamma)
    k = 3 + ceil_fraction(mu / cap)
    r = 2 * k + 1
    n = 2 * ceil_fraction(F(r, 2) / reduced) - 2
    z = F(r) / reduced - n
    epsilon = F(1, 1024 * k)
    c = mu / r
    # Keep the two extra labels as separate classes even if weights coincide.
    weights = (gamma, c * z, c * (1 + epsilon), c * (1 - epsilon))
    sizes = (1, 1, n // 2, n // 2)
    return mu, gamma, reduced, k, r, n, z, epsilon, c, weights, sizes


def class_indices(weights, sizes, quota, strict):
    """Exact predecessor counts for a representative of each weight class."""
    denominator = lcm(quota.denominator, *(w.denominator for w in weights))
    scaled = tuple(w.numerator * (denominator // w.denominator) for w in weights)
    target = quota.numerator * (denominator // quota.denominator)
    total = sum(sizes)
    fac = [factorial(j) for j in range(total + 1)]
    result = []
    for label_class, pivot_weight in enumerate(scaled):
        available = tuple(m - int(j == label_class) for j, m in enumerate(sizes))
        choices = tuple(tuple(comb(m, j) for j in range(m + 1)) for m in available)
        count = 0
        for counts in product(*(range(m + 1) for m in available)):
            before = sum(m * w for m, w in zip(counts, scaled))
            after = before + pivot_weight
            pivotal = before <= target < after if strict else before < target <= after
            if pivotal:
                multiplicity = 1
                for j, selected in enumerate(counts):
                    multiplicity *= choices[j][selected]
                size = sum(counts)
                count += multiplicity * fac[size] * fac[total - 1 - size]
            COUNTS["class_predecessor_profiles"] += 1
        result.append(F(count, fac[total]))
    require(sum(m * p for m, p in zip(sizes, result)) == 1, "class pivot normalization")
    return tuple(result)


def class_pair_difference(weights, sizes, quota, strict):
    available = (sizes[0], sizes[1], sizes[2] - 1, sizes[3] - 1)
    n = sum(available)
    fac = [factorial(j) for j in range(n + 2)]
    count = 0
    for counts in product(*(range(m + 1) for m in available)):
        before = sum((m * w for m, w in zip(counts, weights)), F(0))
        diff = int(winning(before + weights[2], quota, strict))
        diff -= int(winning(before + weights[3], quota, strict))
        require(diff >= 0, "nonnegative high-low marginal comparison")
        if diff:
            multiplicity = 1
            for m, j in zip(available, counts):
                multiplicity *= comb(m, j)
            size = sum(counts)
            count += multiplicity * fac[size] * fac[n - size]
    return F(count, fac[n + 1])


def lower_cases():
    # Grid cases straddle the cap 1/4 and the quota 1/2, including both endpoints' neighborhoods.
    quotas = (F(1, 1000), F(1, 17), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(999, 1000))
    caps = (F(1, 1000), F(1, 64), F(1, 4) - F(1, 1000000), F(1, 4),
            F(1, 4) + F(1, 1000000), F(1, 2), F(1))
    cases = {(q, d) for q in quotas for d in caps}
    cases.update((F(1, 2), F(1, d)) for d in (4096, 16384, 65536))
    cases.update((q, F(1, 10 ** 18)) for q in (F(1, 10 ** 18), F(3, 10 ** 18), 1 - F(1, 10 ** 18)))
    # Here k=4, r=9 and gamma=1/4. An even integer r/q' gives the z=2 boundary.
    for gap in (F(0), F(1, 10 ** 12), -F(1, 10 ** 12)):
        cases.add((F(27, 80) + gap, F(1)))
    # The ceiling defining k changes immediately to either side of these ratios.
    for cap in (F(1, 8), F(1, 4)):
        for gap in (F(0), F(1, 10 ** 12), -F(1, 10 ** 12)):
            q = 2 * cap + gap
            if 0 < q < 1:
                cases.add((q, cap))
    return sorted(cases)


def check_lower_construction():
    z_two = z_tiny = exact_cap_small = exact_cap_quarter = 0
    for quota, cap in lower_cases():
        mu, gamma, reduced, k, r, n, z, epsilon, c, weights, sizes = construction(quota, cap)
        context = f"q={quota}, cap={cap}"
        require(0 < quota < 1 and 0 < cap <= 1, "construction parameters: " + context)
        require(k >= 4 and 0 < reduced <= F(2, 3), "construction k and reduced quota: " + context)
        require(n % 2 == 0 and n < F(r) / reduced <= n + 2 and n >= 3 * k,
                "largest strictly smaller even n: " + context)
        require(0 < z <= 2 and min(weights) > 0, "positive construction weights: " + context)
        require(sum((w * m for w, m in zip(weights, sizes)), F(0)) == 1,
                "construction weight sum: " + context)
        require(max(weights[1:]) <= 2 * c <= mu / k <= cap,
                "ordinary cap inequalities: " + context)
        require(2 * c <= F(1, r) <= F(1, 9) < F(1, 4), "quarter cap inequalities: " + context)
        require(max(weights) == gamma, "maximum exactly min(cap,1/4): " + context)
        if cap <= F(1, 4):
            require(max(weights) == cap, "maximum exactly the prescribed small cap: " + context)
            exact_cap_small += 1
        else:
            exact_cap_quarter += 1
        z_two += int(z == 2)
        z_tiny += int(z < F(1, 1000000))
        a = n // 2 - 1
        require(a - k >= 1 and 3 * (n - 1) >= 8 * k, "balanced selection feasible: " + context)
        absent = F(n - 2 * k, n) * F(n - 1 - 2 * k, n - 1)
        require(absent >= F(1, 16), "two extra labels absent: " + context)
        if n <= 4096:
            require(absent == F(comb(n - 2, 2 * k), comb(n, 2 * k)),
                    "absence probability count identity: " + context)
        probability = central_probability(a, k)
        require(0 < probability <= 1 and 4 * k * probability ** 2 >= 1,
                "construction central probability: " + context)
        if n <= 4096:
            require(probability == F(comb(2 * k, k) * comb(2 * (a - k), a - k), comb(2 * a, a)),
                    "construction central probability identity: " + context)
        balanced = 2 * k * c
        for strict in (False, True):
            require(not winning(balanced + weights[3], mu, strict)
                    and winning(balanced + weights[2], mu, strict),
                    "balanced strict separation for each convention: " + context)
            require(balanced + weights[3] < mu < balanced + weights[2],
                    "balanced event has no tie: " + context)
            COUNTS["construction_convention_certificates"] += 1
        pair_floor = probability / (16 * (n + 1))
        distance_floor = F(n, 2) * (pair_floor - 2 * c * epsilon)
        rho_squared = min(F(1), cap / mu)
        require(distance_floor > 0 and (512 * distance_floor) ** 2 >= rho_squared,
                "rational probability lower certificate: " + context)
        require(F(n, 64 * (n + 1)) >= F(1, 128) and n * c <= 1,
                "distance intermediate coefficients: " + context)
        require(k <= 4 + mu / cap <= 5 * max(F(1), mu / cap),
                "uniform k bound: " + context)
        require(F(49, 4 * k) >= rho_squared, "final squared lower constant: " + context)
        if n <= 48:
            require(absent * probability == F(comb(a, k) ** 2, comb(n, 2 * k)),
                    "retained-event unconditional count: " + context)
            at_mu = {}
            at_original = {}
            for strict in (False, True):
                phi = class_indices(weights, sizes, mu, strict)
                at_mu[strict] = phi
                require(phi[2] - phi[3] == class_pair_difference(weights, sizes, mu, strict),
                        "class pair identity: " + context)
                require(phi[2] - phi[3] >= absent * probability / (n + 1) >= pair_floor,
                        "class index retained-event bound: " + context)
                distance = sum((m * abs(p - w) for m, p, w in zip(sizes, phi, weights)), F(0))
                require(distance >= F(n, 2) * (phi[2] - phi[3] - 2 * c * epsilon)
                        >= distance_floor, "exact class distance inequalities: " + context)
                require((512 * distance) ** 2 >= rho_squared, "exact class lower bound: " + context)
                at_original[strict] = phi if quota == mu else class_indices(weights, sizes, quota, strict)
                original_distance = sum((m * abs(p - w) for m, p, w in zip(sizes, at_original[strict], weights)), F(0))
                require((512 * original_distance) ** 2 >= rho_squared,
                        "original quota class lower bound: " + context)
                COUNTS["exact_class_conventions"] += 1
            if quota != mu:
                equal_vectors(at_original[False], at_mu[True], "class reversal to original quota")
                equal_vectors(at_original[True], at_mu[False], "class reversal to original quota")
            COUNTS["exact_class_constructions"] += 1
        COUNTS["lower_constructions"] += 1
        COUNTS["largest_construction_electorate"] = max(COUNTS["largest_construction_electorate"], n + 2)
        COUNTS["largest_probability_k"] = max(COUNTS["largest_probability_k"], k)
    require(z_two > 0 and z_tiny > 0, "both even-rounding boundary regimes were checked")
    require(exact_cap_small > 0 and exact_cap_quarter > 0, "both maximum-weight regimes were checked")
    COUNTS["exact_small_caps"] = exact_cap_small
    COUNTS["exact_quarter_caps"] = exact_cap_quarter
    COUNTS["rounding_z_equals_two"] = z_two
    COUNTS["rounding_z_near_zero"] = z_tiny


def main():
    if sys.version_info < (3, 10):
        raise VerificationError("Python 3.10 or later is required")
    if len(sys.argv) != 1:
        raise VerificationError("usage: python3 verify.py")
    try:
        require(False, "guard self-check")
    except VerificationError:
        pass
    else:
        raise VerificationError("the verification guard is disabled")
    checks = (
        ("labelled permutations, predecessor counts, reversal", check_small_games),
        ("finite differences and exact polynomial integrals", check_finite_differences_and_integrals),
        ("finite products and likelihood scores", check_product_and_score),
        ("shifted residual and one-scale comparison", check_shifted_comparison),
        ("induction and telescoping scalar bounds", check_scalar_bounds),
        ("central binomial and hypergeometric probabilities", check_central_probabilities),
        ("constructive lower bound and exact class counts", check_lower_construction),
    )
    for name, check in checks:
        check()
        print("PASS " + name, flush=True)
    for name in sorted(COUNTS):
        print(f"{name}: {COUNTS[name]}")
    print("All finite checks passed. Sampled checks do not replace a proof.")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as error:
        print("FAIL: " + str(error), file=sys.stderr)
        sys.exit(1)
