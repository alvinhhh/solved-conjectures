#!/usr/bin/env python3
"""Exact checks of two cubic rules and a quadratic spline rule.

Polynomials use ascending powers over Fraction. VerificationError is active
even under python -O. The checks require only the standard library.
"""

import argparse
from fractions import Fraction as F
import json
from math import comb


class VerificationError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def poly(values):
    result = [F(v) for v in values]
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result or [F(0)]


def add(a, b):
    out = [F(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return poly(out)


def scale(a, q):
    return poly([v * F(q) for v in a])


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return poly(out)


def power(a, n):
    out = poly([1])
    for _ in range(n):
        out = mul(out, a)
    return out


def compose(a, b):
    out = poly([0])
    for coefficient in reversed(a):
        out = add(mul(out, b), poly([coefficient]))
    return out


def evaluate(a, x):
    out = F(0)
    for coefficient in reversed(a):
        out = out * F(x) + coefficient
    return out


def derivative(a):
    return poly([i * a[i] for i in range(1, len(a))])


def integral(a, left=F(0), right=F(1)):
    return sum((v * (right ** (i + 1) - left ** (i + 1)) / (i + 1)
                for i, v in enumerate(a)), F(0))


def lagrange(nodes):
    require(len(set(nodes)) == len(nodes), "nodes must be distinct")
    basis = []
    for i, xi in enumerate(nodes):
        ell = poly([1])
        denominator = F(1)
        for j, xj in enumerate(nodes):
            if j != i:
                ell = mul(ell, poly([-xj, 1]))
                denominator *= xi - xj
        basis.append(scale(ell, 1 / denominator))
    for i, ell in enumerate(basis):
        for j, node in enumerate(nodes):
            require(evaluate(ell, node) == int(i == j),
                    "direct Lagrange cardinal identity failed")
    total = poly([0])
    for ell in basis:
        total = add(total, ell)
    require(total == poly([1]), "partition of unity failed")
    return basis


def bernstein3():
    return [scale(mul(power(poly([0, 1]), i),
                      power(poly([1, -1]), 3 - i)), comb(3, i))
            for i in range(4)]


def determinant(matrix):
    a = [[F(v) for v in row] for row in matrix]
    result = F(1)
    for column in range(len(a)):
        pivot_row = next((r for r in range(column, len(a))
                          if a[r][column] != 0), None)
        if pivot_row is None:
            return F(0)
        if pivot_row != column:
            a[column], a[pivot_row] = a[pivot_row], a[column]
            result = -result
        pivot = a[column][column]
        result *= pivot
        for r in range(column + 1, len(a)):
            ratio = a[r][column] / pivot
            for k in range(column + 1, len(a)):
                a[r][k] -= ratio * a[column][k]
            a[r][column] = F(0)
    return result


def common_cubic(nodes, geometry, expected_weights, expected_c,
                 expected_det, tamper=False):
    require(nodes[0] == 0 and nodes[-1] == 1, "boundary nodes missing")
    require(all(a < b for a, b in zip(nodes, nodes[1:])),
            "nodes are not increasing")
    require(len(geometry) <= 4, "geometry is not in P3")
    require(evaluate(geometry, 0) == 0 and evaluate(geometry, 1) == 1,
            "geometry endpoints failed")
    cardinals = lagrange(nodes)
    oscillant = poly([0])
    for i, ell in enumerate(cardinals):
        oscillant = add(oscillant, scale(ell, (-1) ** i))
    require(oscillant == poly(expected_c), "alternating interpolant differs")
    jacobian = derivative(geometry)
    weights = [integral(mul(ell, jacobian)) for ell in cardinals]
    require(weights == expected_weights, "physical cardinal integrals differ")
    if tamper:
        weights[0] += 1
    measure = integral(jacobian)
    require(measure == 1, "I(1) differs from physical interval length")
    require(sum(weights, F(0)) == measure, "constant moment failed")
    # Monomials in t represent members p composed with F^{-1} of physical S.
    for k in range(4):
        reference_monomial = poly([0] * k + [1])
        moment = integral(mul(reference_monomial, jacobian))
        require(sum((w * t ** k for w, t in zip(weights, nodes)), F(0))
                == moment, "mapped polynomial moment failed: " + str(k))
    bernstein = bernstein3()
    a = [[evaluate(b, t) for b in bernstein] for t in nodes]
    require(all(a[i][i] > 0 for i in range(4)),
            "Schoenberg-Whitney diagonal failed")
    require(determinant(a) == expected_det, "collocation determinant differs")
    moments = [integral(mul(b, jacobian)) for b in bernstein]
    for j in range(4):
        require(sum((a[i][j] * weights[i] for i in range(4)), F(0))
                == moments[j], "A^T w=b failed")
    require(weights[0] < 0 and weights[1] > 0 and weights[2] > 0,
            "weight signs differ")
    norm = sum(map(abs, weights), F(0))
    require(norm >= measure, "unconditional lower bound failed")
    return {"cardinals": cardinals, "c": oscillant, "weights": weights,
            "bernstein_moments": moments, "I1": measure,
            "weight_norm": norm, "determinant": determinant(a),
            "physical_nodes": [evaluate(geometry, t) for t in nodes]}


def affine(tamper=False):
    result = common_cubic(
        [F(0), F(1, 6), F(5, 6), F(1)], poly([0, 1]),
        [F(-1, 10), F(3, 5), F(3, 5), F(-1, 10)],
        [1, -20, 54, -36], F(25, 216), tamper)
    require(derivative(poly([0, 1])) == poly([1]),
            "identity geometry derivative failed")
    # Convert directly reconstructed c(t) to y in [-1,1], t=(y+1)/2.
    cy = compose(result["c"], poly([F(1, 2), F(1, 2)]))
    require(cy == poly([0, F(7, 2), 0, F(-9, 2)]), "y conversion failed")
    maximum_squared = F(343, 243)
    # M^2-c(y)^2 = (27y^2-7)^2 [1+27(1-y^2)]/972 >= 0.
    # Both factors are nonnegative for -1<=y<=1. At y^2=7/27 the
    # square vanishes. This root exists inside the interval, so the bound
    # is attained and is the exact norm squared, with no approximate root.
    square_factor = power(poly([-7, 0, 27]), 2)
    positive_factor = add(poly([1]), scale(poly([1, 0, -1]), 27))
    require(sub(poly([maximum_squared]), power(cy, 2))
            == scale(mul(square_factor, positive_factor), F(1, 972)),
            "affine supremum polynomial certificate failed")
    root_squared = F(7, 27)
    require(0 < root_squared < 1, "maximum not attained in interval")
    require(maximum_squared > 0, "norm squared is not positive")
    require(result["weight_norm"] ** 2 > maximum_squared * result["I1"] ** 2,
            "affine strict violation failed")
    require(result["weight_norm"] == F(7, 5), "affine norm differs")
    require(result["weights"][3] < 0, "affine endpoint sign differs")
    result.update({"sup_norm_squared": maximum_squared,
                   "squared_violation_gap": result["weight_norm"] ** 2
                   - maximum_squared,
                   "sup_certificate": "M^2-c(y)^2=(27y^2-7)^2*(28-27y^2)/972"})
    return result


def mapped():
    nodes = [F(0), F(1, 4), F(3, 4), F(1)]
    geometry = poly([0, F(3, 23), 0, F(20, 23)])
    result = common_cubic(
        nodes, geometry, [F(-1, 138), F(24, 138), F(88, 138), F(27, 138)],
        [1, -18, 48, -32], F(81, 512))
    jacobian = derivative(geometry)
    require(jacobian == poly([F(3, 23), 0, F(60, 23)]),
            "positive Jacobian certificate failed")
    # 3/23+(60/23)t^2 >= 3/23 >0: regular increasing bijection.
    require(jacobian[0] > 0 and jacobian[2] > 0,
            "Jacobian positivity failed")
    controls = [F(0), F(1, 23), F(2, 23), F(1)]
    rebuilt = poly([0])
    for control, b in zip(controls, bernstein3()):
        rebuilt = add(rebuilt, scale(b, control))
    require(rebuilt == geometry, "same-space spline geometry controls failed")
    require(result["physical_nodes"] == [F(0), F(17, 368), F(171, 368), F(1)],
            "physical nodes differ")
    c = result["c"]
    # 1-c=2t(4t-3)^2 and 1+c=2(1-t)(4t-1)^2. Thus |c|<=1.
    require(sub(poly([1]), c) == scale(mul(poly([0, 1]),
            power(poly([-3, 4]), 2)), 2), "upper norm certificate failed")
    require(add(poly([1]), c) == scale(mul(poly([1, -1]),
            power(poly([-1, 4]), 2)), 2), "lower norm certificate failed")
    require(abs(evaluate(c, 0)) == 1, "norm bound not attained")
    require(derivative(c) == scale(mul(poly([F(-1, 4), 1]),
            poly([F(-3, 4), 1])), -96), "critical point factorization failed")
    require(result["weight_norm"] == F(70, 69), "mapped norm differs")
    require(result["weight_norm"] > result["I1"], "mapped violation failed")
    require(result["weights"][3] > 0, "mapped endpoint sign differs")
    # Independently check the claimed whole family using exact coefficients
    # of 3*(int t^2 ell_i + e int ell_i), the numerator over 1+3e.
    zero_moments = [integral(ell) for ell in result["cardinals"]]
    second_moments = [integral(mul(poly([0, 0, 1]), ell))
                      for ell in result["cardinals"]]
    family_numerators = [poly([3 * a, 3 * b])
                         for a, b in zip(second_moments, zero_moments)]
    require(family_numerators == [poly([F(-1, 60), F(1, 6)]),
            poly([F(2, 15), F(4, 3)]), poly([F(2, 3), F(4, 3)]),
            poly([F(13, 60), F(1, 6)])], "family weight formula differs")
    for numerator, w in zip(family_numerators, result["weights"]):
        require(evaluate(numerator, F(1, 20)) / (1 + F(3, 20)) == w,
                "family specialization failed")
    result.update({"sup_norm": F(1), "violation_gap": F(1, 69),
                   "jacobian_lower_bound": F(3, 23),
                   "geometry_controls": controls,
                   "unweighted_reference_cardinal_integrals": zero_moments,
                   "t2_cardinal_integrals": second_moments,
                   "family_weight_numerators_over_1_plus_3e": family_numerators,
                   "sup_certificates": ["1-c(t)=2t(4t-3)^2",
                                        "1+c(t)=2(1-t)(4t-1)^2"]})
    return result


def quadratic_secondary():
    # In centered coordinates a basis is 1, y, y², y|y|.
    nodes = [F(-1), F(-3, 4), F(3, 4), F(1)]
    rows = [[F(1), y, y*y, y*abs(y)] for y in nodes]
    require(determinant(rows) != 0, "quadratic basis not unisolvent")
    weights = [F(-11, 42), F(16, 21), F(16, 21), F(-11, 42)]
    for j, expected in enumerate([F(1), F(0), F(1, 3), F(0)]):
        require(sum((weights[i] * rows[i][j] for i in range(4)), F(0))
                == expected, "quadratic moment failed")
    positive_piece = poly([0, F(25, 3), F(-28, 3)])
    negative_piece = poly([0, F(25, 3), F(28, 3)])
    require(evaluate(positive_piece, 0) == evaluate(negative_piece, 0)
            and evaluate(derivative(positive_piece), 0)
            == evaluate(derivative(negative_piece), 0), "quadratic C1 failed")
    for i, y in enumerate(nodes):
        require(evaluate(positive_piece if y >= 0 else negative_piece, y)
                == (-1) ** i, "quadratic alternation failed")
    require(negative_piece == scale(compose(positive_piece, poly([0, -1])), -1),
            "quadratic oddness failed")
    maximum = F(625, 336)
    vertex = F(25, 56)
    require(positive_piece == sub(poly([maximum]),
            scale(power(poly([-vertex, 1]), 2), F(28, 3))),
            "quadratic upper supremum certificate failed")
    require(add(positive_piece, poly([1]))
            == mul(poly([1, -1]), poly([1, F(28, 3)])),
            "quadratic lower supremum certificate failed")
    require(0 < vertex < 1 and maximum > 1, "quadratic norm attainment failed")
    norm = sum(map(abs, weights), F(0))
    require(norm == F(43, 21) and norm - maximum == F(3, 16),
            "quadratic strict violation failed")
    return {"weight_norm": norm, "sup_norm": maximum,
            "violation_gap": norm - maximum, "basis_collocation_determinant":
            determinant(rows)}


def serializable(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {k: serializable(v) for k, v in value.items()}
    if isinstance(value, list):
        return [serializable(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tamper", action="store_true",
                        help="inject a bad affine weight that must fail even under -O")
    args = parser.parse_args()
    results = {"affine_P3": affine(args.tamper), "mapped_P3": mapped(),
               "quadratic_C1_secondary": quadratic_secondary(),
               "status": "all exact checks passed"}
    print(json.dumps(serializable(results), indent=2))


if __name__ == "__main__":
    main()
