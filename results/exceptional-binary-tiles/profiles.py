"""Audit the printed classes using explicit nine-bit sets, one row at a time."""
from ast import literal_eval
from collections import Counter
from math import factorial
import sys


def check(p, *details):
    if not p:
        raise ArithmeticError(details)


def read(lines):
    classes = []
    bases = {}
    flag = False
    for line in lines:
        line = line.strip()
        if line.startswith("class "):
            label, data = line[6:].split(" ", 1)
            entries, order = data.split(" stabilizer ")
            directions, shifts = literal_eval(entries.replace(") (", "), ("))
            check(int(label) == len(classes)+1)
            classes.append((directions, shifts, int(order)))
        elif line == "generator table":
            flag = True
        elif flag and line and line[0].isdigit():
            i, row = line.split(" ", 1)
            a, b, c = literal_eval(row)
            bases[int(i)] = (0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)
    check(len(bases) == 30 and len(classes) == 723)
    return classes, bases


def main():
    classes, bases = read(sys.stdin)
    c = (0, 1, 2, 4, 8, 16, 32, 63)
    missing = {x ^ y for x in c for y in c if x != y}
    profiles, periods, stabilizers = Counter(), Counter(), Counter()
    seen = set()
    order = factorial(8) * 1344 * 2**24
    mass = 0
    for d, shifts, stab in classes:
        points = frozenset((y << 6) ^ shifts[y] ^ z for y in range(8) for z in bases[d[y]])
        check(len(points) == 64 and points not in seen and min(points) >= 0 and max(points) < 512)
        seen.add(points)
        check({x ^ y for x in points for y in c} == set(range(512)))
        counts = [0]*512
        for x in points:
            for y in points:
                counts[x ^ y] += 1
        check({x for x in range(64) if not counts[x]} == missing)
        profiles[counts.count(0)-28] += 1
        periods[counts.count(64)] += 1
        stabilizers[stab] += 1
        check(order % stab == 0)
        mass += order // stab
    check(mass == 3409560000 * 8**8)
    check(profiles[0] == 246 and max(profiles) == 64 and profiles[64] == 3)
    check(periods == {1: 723} and stabilizers[1] == 5)
    check(max(stabilizers) == 172032 and stabilizers[172032] == 2)
    print("extra missing differences / classes", sorted(profiles.items()))
    print("period group orders / classes", sorted(periods.items()))
    print("rigid classes", stabilizers[1])
    print("largest stabilizer and number of classes", max(stabilizers), stabilizers[max(stabilizers)])
    print("normalized stacks", mass)


if __name__ == "__main__":
    main()
