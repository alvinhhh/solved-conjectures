"""Exact finite tests of the rounded singleton and two-point arguments."""
from collections import Counter
from itertools import combinations, product


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def profile(w, k):
    return tuple(sorted(Counter(tuple(w[i] for i in pos)
                                for j in range(1, k + 1)
                                for pos in combinations(range(len(w)), j)).items()))


def rank_column(n, d, prime, column):
    # Calculate the rational numerator before any rounding.
    scaled = [x if h < 2 else x // (d*d*n**(h-1))
              for h, x in enumerate(column)]
    out = []
    for i in range(n + 1):
        num = sum(x*i**h for h, x in enumerate(scaled)) + prime*i
        y = num // prime
        require(2*prime*y < 2*num + 1 < 2*prime*(y+1), "strict grid margin")
        # A scaled form of the moment cost, with denominator P removed.
        def cost(b):
            return prime*(b*b+b) - (2*num+1)*b
        require(cost(y) < cost(y+1) and (not y or cost(y) < cost(y-1)), "rank minimum")
        out.append(y)
    require(out[0] == 0 and all(1 <= b-a <= 3 for a, b in zip(out, out[1:])),
            "rank increments")
    return tuple(out)


def grid_case(q, d, n, prime):
    require(prime > n**(d+1) and all(prime % j for j in range(2, prime)), "prime")
    # Group all ambient words by counts, independently of the grid.
    alphabet = range(q)
    fibers = Counter(profile(w, d+2) for w in product(alphabet, repeat=n))
    values = sorted({0, 1, prime//2, prime-1})
    cols = Counter(rank_column(n, d, prime, c) for c in product(values, repeat=d+1))
    samples = 0
    tested = set()
    for marker in alphabet:
        others = [x for x in alphabet if x != marker]
        for choice in product(cols, repeat=q-1):
            ranks = dict(zip(others, choice))
            word = [marker]
            mult = 1
            for col in choice:
                mult *= cols[col]
            samples += mult
            for i in range(n):
                for x in others:
                    word.extend([x]*(ranks[x][i+1] - ranks[x][i]))
                word.append(marker)
            tested.add(tuple(word[:n]))
    for w in tested:
        require(fibers[profile(w, d+2)] == 1, ("nonsingleton prefix", w))
    require(samples == q*len(values)**((q-1)*(d+1)), "lost multiplicity")
    return samples, len(tested), sum(fibers.values())


def residues(prime, length, start, extra):
    # Freeze the nonlinear terms and enumerate the lower two columns.
    rows = [tuple((a+b*i+extra*i*i) % prime for i in range(start, start+length))
            for a, b in product(range(prime), repeat=2)]
    for i, j in combinations(range(length), 2):
        require(len({(row[i], row[j]) for row in rows}) == prime**2, "two-point map")
    bounds = 0
    for z in range(1, length+1):
        for high in (False, True):
            good = {x for x in range(prime) if (prime-x if high else x)*length <= prime*z}
            require(2*length*len(good) >= prime*z, "endpoint mass")
            totals = [sum(x in good for x in row) for row in rows]
            require(sum(totals) == prime*length*len(good), "first moment")
            require(sum(x*(x-1) for x in totals) == length*(length-1)*len(good)**2,
                    "second factorial moment")
            require(totals.count(0)*z <= 2*prime**2, "miss bound")
            bounds += 1
    return bounds


def main():
    cases = [(2, 1, 10, 101), (3, 1, 8, 67), (3, 2, 7, 347), (2, 3, 7, 2411)]
    totals = tuple(map(sum, zip(*(grid_case(*case) for case in cases))))
    bounds = sum(residues(*case) for case in [(11, 7, 1, 0), (19, 8, 3, 4), (31, 13, 7, 2)])
    # Check that distinct indices alone would be insufficient modulo 8.
    require(len({(a, (a+2*b) % 8) for a, b in product(range(8), repeat=2)}) == 32,
            "composite-modulus control")
    require(profile((1, 0, 0, 1), 2) == profile((0, 1, 1, 0), 2)
            and profile((1, 0, 0, 1), 3) != profile((0, 1, 1, 0), 3),
            "order control")
    print("grid arrays, distinct prefixes, ambient words:", *totals)
    print("window bounds:", bounds, "negative controls: 2")


if __name__ == "__main__":
    main()
