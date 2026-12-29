"""Exact arithmetic checks for the cyclic component estimates."""
from fractions import Fraction as Q


def check(condition, case):
    if not condition:
        raise ArithmeticError(case)


def margin(t, h):
    if h is None:
        return 61 * (41 * (t - 6) + 55) - 4 * (41 * t + 70)
    b = t - 2 + h * (1 - Q(t + 2, 3))
    return 61 * (41 * b + 50 - 25 * h) - 13 * (2 - h) * (41 * t + 70)


for defect in (0, 1, None):
    start = margin(6, defect)
    slope = margin(7, defect) - start
    check(start > 0 and slope > 0, (defect, start, slope))
    print('h', defect, 'margin at t=6', start, 'slope', slope)

for d, budget, costs in (
    (3, 61, (26 + 2 * 17, 3 * 17)),
    (3, 61 - 2 * 26, (9, 26 - 18, 13 - 4)),
    (4, 122 - 3 * 26, (4 * 9, 17 + 3 * 9, 2 * 17 + 9, 26 + 17)),
):
    check(min(costs) >= 0 and max(costs) <= budget, (d, costs))

for h, rank, offset in ((0, 1, 2), (1, 1, 1), (0, 2, 3)):
    for b in (1, 2):
        n = 2 * b + offset
        m = n + rank - 1
        z = 4 * n - 2 * m - b
        V = n + 2 * z + Q(b, 5)
        M = Q(4 * n + 5 * z + b, 2)
        J = 41 * M - 60 * V
        check(J == (-13 * (2 - h) if rank == 1 else -4), (h, rank, b, J))
        check(V == Q(41 * b, 5) + (10 - 5 * h if rank == 1 else 11),
              (h, rank, b, V))
print('All arithmetic checks passed.')
