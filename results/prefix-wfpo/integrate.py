"""A second certificate for the upper bound, with a 64-cell partition.

Integrate the polynomial majorant of the inverse area on its two branches.
Use the unexpanded cost and a separate geometric remainder at each endpoint.
"""

from fractions import Fraction as Q


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def polynomial_integral(coefficients, end):
    return sum(a * end**i / i for i, a in enumerate(coefficients, 1))


def area(y):
    """Integrate the function of q in section 4 of the proof.

    Put q = beta*t^2 on the interior branch, q = beta*U*t on
    the boundary branch. Both numerical denominators have form 1-w,
    with 0 <= w <= beta. Integrate powers 0,...,15, and bound the
    remainder from degree 16 by w^16/(1-beta).
    """
    beta = Q(3, 5)
    v = beta * y
    u = 1 - v
    total = Q(0)
    for j in range(17):
        a = 2 * beta**(j + 2)
        b = beta**2 * v * u * (beta * u)**j
        p = [Q(0)] * (2*j + 1) + [a, -2*a, a]
        q = [Q(0)] * j + [b, -b]
        first = polynomial_integral(p, u)
        second = polynomial_integral(q, Q(1)) - polynomial_integral(q, u)
        require(min(first, second) >= 0, "negative integral")
        total += (first + second) / (1 if j < 16 else 1 - beta)
    return total


def cost(y):
    z = 1/(1+y)
    c, e, b = Q(2, 5), Q(3, 5), Q(6, 25)
    k = e * (Q(1001, 1000)*max(z-c, 0) + max(z-c-b, 0)**2/(4*b))
    return k - c*e*min(y, 1)*z*z


def verify():
    grid = [Q(j, 64) for j in range(65)]
    height = [cost(y) for y in grid]
    require(min(height) == height[-1] == Q(3, 50000), "end value")
    require(all(x+z >= 2*y for x, y, z in zip(height, height[1:], height[2:])),
            "convexity on grid")
    running = Q(2, 5) + Q(1, 25000)
    bounds = []
    for left, right in zip(grid, grid[1:]):
        running += (right-left) * (cost(left)+cost(right)) / 2
        bounds.append(running + area(left))
    worst = max(bounds)
    require(worst < Q(599, 1000), "reserve estimate")
    require(worst + Q(3, 20000) < Q(3, 5), "rounding allowance")
    print("64 cells passed. Maximum at cell", bounds.index(worst))
    print("Floor of maximum times 10^12", (10**12 * worst) // 1)


if __name__ == "__main__":
    verify()
