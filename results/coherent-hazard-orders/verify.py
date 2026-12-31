"""Check a two-component survival copula using exact sparse polynomials."""

from fractions import Fraction


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, Fraction(0)) + coefficient
    return {exponent: value for exponent, value in result.items() if value}


def scale(polynomial, coefficient):
    return {exponent: value * coefficient for exponent, value in polynomial.items()
            if value * coefficient}


def multiply(*polynomials):
    result = {(0, 0): Fraction(1)}
    for polynomial in polynomials:
        product = {}
        for (i, j), a in result.items():
            for (k, l), b in polynomial.items():
                exponent = (i + k, j + l)
                product[exponent] = product.get(exponent, Fraction(0)) + a * b
        result = {exponent: value for exponent, value in product.items() if value}
    return result


def power(polynomial, exponent):
    return multiply(*(polynomial for _ in range(exponent)))


def compose(polynomial, first, second):
    return add(*(scale(multiply(power(first, i), power(second, j)), coefficient)
                 for (i, j), coefficient in polynomial.items()))


def derivative(polynomial, axis):
    result = {}
    for exponent, coefficient in polynomial.items():
        degree = exponent[axis]
        if degree:
            reduced = list(exponent)
            reduced[axis] -= 1
            result[tuple(reduced)] = coefficient * degree
    return result


def evaluate(polynomial, first, second):
    return sum((coefficient * first ** i * second ** j
                for (i, j), coefficient in polynomial.items()), Fraction(0))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    one = {(0, 0): Fraction(1)}
    u = {(1, 0): Fraction(1)}
    v = {(0, 1): Fraction(1)}
    zero = {}
    one_minus_u = add(one, scale(u, -1))
    one_minus_v = add(one, scale(v, -1))
    epsilon = Fraction(1, 64)
    independent = multiply(u, v)
    perturbation = multiply(u, v, one_minus_u, one_minus_v,
                            add(u, scale(v, -1)))
    survival = add(independent, scale(perturbation, epsilon))

    mixed_perturbation = derivative(derivative(perturbation, 0), 1)
    density = derivative(derivative(survival, 0), 1)
    require(density == add(one, scale(mixed_perturbation, epsilon)),
            "Mixed derivative identity failed")
    coefficient_bound = sum(map(abs, mixed_perturbation.values()), Fraction(0))
    # Each monomial has absolute value at most one on the closed unit square.
    lower_bound = 1 - epsilon * coefficient_bound
    require(lower_bound > 0, "The density bound does not prove positivity")

    require(compose(survival, u, one) == u, "First margin failed")
    require(compose(survival, one, v) == v, "Second margin failed")
    require(compose(survival, u, zero) == zero, "Lower boundary failed")
    require(compose(survival, zero, v) == zero, "Left boundary failed")
    diagonal = compose(survival, u, u)
    require(diagonal == power(u, 2), "Survival diagonal changed")
    failure = add(u, v, scale(one, -1),
                  compose(survival, one_minus_u, one_minus_v))
    require(compose(failure, u, u) == power(u, 2),
            "Failure copula diagonal changed")

    numerator = multiply(v, derivative(survival, 1))
    expected_ratio = add(one, scale(multiply(u, power(one_minus_u, 2)),
                                    -epsilon))
    require(compose(numerator, u, u) == multiply(diagonal, expected_ratio),
            "Diagonal derivative ratio identity failed")
    half = Fraction(1, 2)
    ratio = evaluate(numerator, half, half) / evaluate(survival, half, half)
    require(ratio == Fraction(511, 512), "Midpoint derivative ratio failed")
    # With v = exp(-y), this ratio is the y derivative of -log(S).
    require(ratio < 1, "The midpoint derivative must be below one")

    print(f"epsilon={epsilon}; mixed perturbation coefficient bound={coefficient_bound}")
    print(f"Density is at least {lower_bound} on the unit square.")
    print("Margins and both copula diagonals agree with independence.")
    print("At u=v: v*dS/dv / S = 1 - epsilon*v*(1-v)^2.")
    print(f"At u=v=1/2: v*dS/dv / S = {ratio} < 1.")


if __name__ == "__main__":
    main()
