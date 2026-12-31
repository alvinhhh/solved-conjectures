"""Recover the three opposite-side intersections with rational determinants."""

from fractions import Fraction as F


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def plus(u, t, v):
    return u[0] + t * v[0], u[1] + t * v[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def square(u):
    return u[0] ** 2 + u[1] ** 2


def product(a, b, c, p):
    # Solve a + r (p-a) = b + s (c-b) in both line parameters.
    u, v, w = sub(p, a), sub(c, b), sub(b, a)
    denom = det(u, v)
    require(denom != 0, "parallel lines")
    r, s = F(det(w, v), denom), F(det(w, u), denom)
    foot = plus(a, r, u)
    require(r > 1 and 0 < s < 1, "segment order")
    require(foot == plus(b, s, v), "intersection")
    value = (r - 1) * square(u)
    require(value > 0 and value ** 2 == square(u) * square(sub(p, foot)),
            "distance product")
    return foot, value


def main():
    a, b, c, p = (0, 1), (-2, 0), (2, 0), (0, F(1, 15))
    area = det(sub(b, a), sub(c, a))
    require(area != 0, "degenerate triangle")
    vertices = a, b, c
    triples = [vertices[i:] + vertices[:i] for i in range(3)]

    sides = [square(sub(y, z)) for _, y, z in triples]
    require(sides == [16, 5, 5], "side order")
    barycentric = [F(det(sub(y, p), sub(z, p)), area) for _, y, z in triples]
    require(barycentric == [F(1, 15), F(7, 15), F(7, 15)], "interior point")
    feet, values = zip(*(product(x, y, z, p) for x, y, z in triples))
    require(feet == ((0, 0), (F(7, 4), F(1, 8)), (F(-7, 4), F(1, 8))),
            "opposite-side points")
    require(values == (F(14, 225), F(6307, 1800), F(6307, 1800)), "products")
    left = sum(values)
    right = F(sum(sides[:2]), 3)
    require(left == F(707, 100) and right == 7 and left > right, "gap")
    print(f"{left} > {right}, difference {left - right}")


if __name__ == "__main__":
    main()
