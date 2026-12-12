"""Exact small examples for finite Lindahl reports. Python 3.10 or later."""
from fractions import Fraction as F
from math import ceil, floor


def require(ok, message):
    if not ok:
        raise ValueError(message)


def limits(budgets, projects, slots, peak, eps):
    """Return the box height, scale, two grids and fraction bounds."""
    n = len(budgets)
    total, low = sum(budgets), min(budgets)
    value = projects * total * peak
    cap = 2 * (value + 1) / low
    height = max(F(1), total, cap)
    loss = projects + 2 / cap
    eta = min(F(1), eps / (2 + loss * value / low))
    scale = low / (low + loss * eta)
    factor = (projects * slots * (total + peak + cap)
              + cap + projects * total + total + n * total)
    rho = eta / factor
    lip = max(2 + cap, 1 + projects * (total + slots), 3 + 4 * slots / total)
    grid = ceil((1 + (1 + n) * lip) * 4 * n * height / rho)
    mesh = ceil(2 * n * (1 + lip) / rho)
    den = scale.denominator * mesh
    return height, scale, grid, mesh, den, ceil(max(1, total) * den)


def corner():
    eps = F(1, 100)
    h, scale, grid, mesh, den, num = limits([F(4)], 1, 1, 1, eps)
    require((h, scale, grid, mesh) == (4, F(7600, 7609), 1738880, 117040), "grids")

    def label(vertex, upper=True):
        # One price share. Projection onto the simplex always gives one.
        v = tuple(F(a, grid) for a in vertex)
        y, multiplier = h * v[0], min(F(5, 2), h * v[1])
        nxt = (max(0, min(h, y + 1 - multiplier)) / h,
               max(0, min(F(5, 2), multiplier + y - 4)) / h, 1 / h)
        return next((j for j in range(3) if nxt[j] < v[j] or
                     (upper and v[j] == 1)), 3)

    def valid(chain, index):
        return (len(chain) == 4 and len(set(chain)) == 4
                and all(0 <= a <= grid for v in chain for a in v)
                and all(all(x <= y for x, y in zip(v, w)) and sum(w) == sum(v) + 1
                        for v, w in zip(chain, chain[1:]))
                and all(x + 1 == y for x, y in zip(chain[0], chain[-1]))
                and set(map(label, chain)) == set(range(4))
                and label(chain[index]) == 3)

    path = [(grid - 1, 0, grid // 4)]
    for j in (2, 1, 0):
        path.append(tuple(a + (i == j) for i, a in enumerate(path[-1])))
    labels = list(map(label, path))
    require(valid(path, 0) and labels == [3, 2, 1, 0], "incomplete cell")
    require(label(path[-1], upper=False) != 0, "upper face comparison")
    require(not valid(path, 1) and not valid(path[::-1], 3)
            and not valid([path[0]] * 4, 0), "invalid cell accepted")
    x = scale * F(floor(mesh * h * path[0][0] / grid), mesh)
    require(x == F(2340795, 585893) and 4 - eps <= x <= 4, "unit price and regret")
    require(x.denominator <= den and x.numerator <= num, "size")
    print(f"Cell labels {labels}, price 1, funding {x}")


def shared_cap():
    budgets = [F(1, 2)] * 2
    eps = F(1, 4)
    x = F(6403200, 6403201)
    cuts = [F(1, 2), F(1, 2), F(1)]
    require(0 <= x <= 1 and all(x / 2 <= b for b in budgets), "affordability")
    for endpoints, expected in ((sorted(set(cuts)), False), (cuts, True)):
        _, scale, _, mesh, den, num = limits(budgets, 1, len(endpoints), 2, eps)
        left = [0] + endpoints[:-1]

        def value(t):
            return sum((1 + (b <= F(1, 2))) * (min(t, b) - min(t, a))
                       for a, b in zip(left, endpoints))

        regret = value(1) - value(x)
        require(regret == F(1, 6403201) <= eps and scale == F(80, 87), "economics")
        require(x.numerator <= num and den >= 2 and
                (x.denominator <= den) == expected, "denominator test")
        print(f"Slots {len(endpoints)}, mesh {mesh}, denominator cap {den}, "
              f"regret {regret}, accepted {expected}")


if __name__ == "__main__":
    corner()
    shared_cap()
