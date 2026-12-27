#!/usr/bin/env python3
"""Cubic inequalities for mean cover time when drawing triples on seven points.
Python 3.10+, standard library. All proof inputs are included here.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multisets, permutations, product
from functools import cache


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


# Low degree first, evaluated at the root in (37/100, 371/1000).
P = (-27, 36, 117, -66, 52)


def poly(x):
    return sum(c*x**i for i, c in enumerate(P))


def isolate():
    # Irreducible mod 5: no linear or monic quadratic factor.
    require(P[4] % 5 and all(poly(x) % 5 for x in range(5)))
    for t, u in product(range(5), repeat=2):
        r = list(P)
        for i in (4, 3, 2):
            r[i-1] -= r[i]*t
            r[i-2] -= r[i]*u
        require(r[0] % 5 or r[1] % 5)
    lo, hi = Q(37, 100), Q(371, 1000)
    require(poly(lo) < 0 < poly(hi))
    require(36 + 234*lo > 198*hi**2)
    for _ in range(100):
        mid = (lo+hi)/2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    require(poly(lo) < 0 < poly(hi))
    return lo, hi


LO, HI = isolate()


def pivot(rows, k, j):
    """Normalize row k and clear column j in the other rows."""
    d = rows[k][j]
    rows[k] = [x/d for x in rows[k]]
    for i, r in enumerate(rows):
        if i != k and r[j]:
            rows[i] = [x-r[j]*y for x, y in zip(r, rows[k])]


class K:
    """Q[a] modulo P. Coefficients are always Fractions."""
    def __init__(self, x):
        if isinstance(x, K):
            self.c = x.c
        elif isinstance(x, tuple):
            self.c = x
        else:
            require(isinstance(x, (Q, int)))
            self.c = (Q(x), Q(0), Q(0), Q(0))

    def __bool__(self):
        return any(self.c)

    def __neg__(self):
        return K(tuple(-x for x in self.c))

    def __add__(self, other):
        return K(tuple(x+y for x, y in zip(self.c, K(other).c)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        z = [Q(0)] * 7
        v = K(other).c
        for i, x in enumerate(self.c):
            if x:
                for j, y in enumerate(v):
                    if y:
                        z[i+j] += x*y
        for i in (6, 5, 4):
            if z[i]:
                m = z[i]/P[4]
                for j in range(4):
                    z[i-4+j] -= m*P[j]
        return K(tuple(z[:4]))

    __rmul__ = __mul__

    def inv(self):
        if not any(self.c[1:]):
            return K(1/self.c[0])
        cols = [(self*e).c for e in BASIS]
        rows = [list(r)+[Q(i == 0)] for i, r in enumerate(zip(*cols))]
        for k in range(4):
            i = next(i for i in range(k, 4) if rows[i][k])
            rows[k], rows[i] = rows[i], rows[k]
            pivot(rows, k, k)
        result = K(tuple(r[-1] for r in rows))
        require(not (self*result - 1))
        return result

    def __truediv__(self, other):
        return self*K(other).inv()

    def __rtruediv__(self, other):
        return self.inv()*other

    def lower(self):
        return sum(c*(LO if c >= 0 else HI)**i for i, c in enumerate(self.c))


BASIS = [K(tuple(Q(i == j) for j in range(4))) for i in range(4)]
a = BASIS[1]
b = (1-a)/4
ratio = a/b
mu = 1/a + 7/(3*(1-a)) - 16/(3+a) + 3
tangent = (K(0), 1/a, K(Q(5, 2)), 1/(3*b))  # indexed by size of Y

# Integer seeds divided by SCALE. A zero in a dependent coordinate
# is a placeholder overwritten by local_vector. Block numbers are zero-based.
SCALE = 10**10
G_SEED = [61901156514, 54027907819, 54331316359, 51865332354, 46579201693, 55656602550, 36325252489, 54886611975, 11617525126, 36307505121, 1734430492, 31254523538, 53171260844, 3097049230, 39815374865, 4468864470, 30767153037]
SQUARES = [
    (0, 1036093972, [0, 0, 0, 2465231, 0, 0, 0, -15188947, 0, 0, 0, -23742625, 0, -7839687764, 7899165002]),
    (0, 162249852931, [0, 0, 0, 3268073893, 0, -510937158, 399177062, 3287822238, 0, -399177062, 510937158, 3520655442, -3268073893, -4352273149, -2456204531]),
    (0, 214304069387, [0, 0, 0, -4445920117, 0, 270664532, -494840601, -3171604869, 0, 494840601, -270664532, -2867115246, 4445920117, 3539237959, 2499482156]),
    (0, 26030896976, [0, 0, 0, -995068922, 0, -995068922, -995068922, -3644729594, 0, -995068922, -995068922, -3644729594, -995068922, -3644729594, -3644729594]),
    (1, 19126170264, [0, 0, 0, 0, 0, 0, 0, -10000000000, 0, 0, 0, 10000000000, 0, 0, 0]),
    (1, 673424046, [-5968235318, 0, 0, 0, 0, 0, 0, -10000000000, 0, 0, 0, 0, 0, 0, 7158896845]),
    (1, 3779377655, [-333336131, 0, 0, 2876512740, 0, 2876512740, -72266603, -2887345580, 0, 2876512740, -72266603, -2887345580, -72266603, -2887345580, 5620331610]),
    (1, 1007314074, [1394288854, 0, 0, -3960685503, 0, -3960685503, 2389653657, 3105775611, 0, -3960685503, 2389653657, 3105775611, 2389653657, 3105775611, -1948399343]),
    (1, 18070347055, [5562639937, 0, 0, -1604949981, 0, -1604949981, 2740469812, -3262408681, 0, -1604949981, 2740469812, -3262408681, 2740469812, -3262408681, -2613610299]),
    (1, 832892835, [0, 0, 0, -130621848, 0, 3982428763, 2628461958, 5153742648, 0, -3851806915, -2717597931, -5328515528, 89135973, 174772880, 0]),
    (1, 943046664, [2350441472, 0, 0, 2118442415, 0, 2118442415, -2349331882, 3044147925, 0, 2118442415, -2349331882, 3044147925, -2349331882, 3044147925, -5120020971]),
    (1, 5900129787, [-2712478549, 0, 2179776179, -317441915, 2179776179, -317441915, -2728352486, 3842958008, 2179776179, -317441915, -2728352486, 3842958008, -2728352486, 3842958008, -2164213605]),
    (1, 20124492625, [-3520764585, 0, -2974584086, -2682244058, -2974584086, -2682244058, 1656703749, 2639993356, -2974584086, -2682244058, 1656703749, 2639993356, 1656703749, 2639993356, 2992943378]),
    (1, 16104688711, [0, 0, 4206014340, 1760811092, 2571129597, 1076380903, 3379160967, 0, -6777143937, -2837191996, -1281994430, 0, -2097166537, 0, 0]),
    (1, 25314684858, [2722474493, 0, -54382273, -722498967, -54382273, -722498967, 2517643473, -3555062221, -54382273, -722498967, 2517643473, -3555062221, 2517643473, -3555062221, 4119073493]),
    (1, 29972108484, [5431799143, 0, 1626589358, -519183894, 1626589358, -519183894, -625439996, -2381474495, 1626589358, -519183894, -625439996, -2381474495, -625439996, -2381474495, -5950658172]),
    (2, 31653741533, [0, 4073620823, -4073620823, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5779758939, -5779758939]),
    (2, 6183850929, [0, 0, 0, 0, 3678099696, 0, 0, 6039170690, -3678099696, 0, 0, -6039170690, 0, 0, 0]),
    (2, 6536387786, [3651139329, 1582023776, 1582023776, 2874177288, 1723873307, 0, 0, -4083994050, 1723873307, 0, 0, -4083994050, -3355618969, -3379424230, -3379424230]),
    (2, 18776950981, [1508221373, -1094670343, -1094670343, -3090539730, 2815715687, 0, 0, -5326124068, 2815715687, 0, 0, -5326124068, 3038851254, 1405507805, 1405507805]),
    (2, 5270873196, [6802572479, 1549975316, 1549975316, -1993286738, 1695792972, 0, 0, -2240053429, 1695792972, 0, 0, -2240053429, -1090448632, -3739704810, -3739704810]),
    (2, 3349140384, [-523851014, 2595167325, 2595167325, 2221626665, -2319752436, 0, 0, 4576374161, -2319752436, 0, 0, 4576374161, -2119336514, -3477044527, -3477044527]),
    (2, 13587821980, [0, 0, 0, 0, 2479541605, 3938523167, 3938523167, 3581611921, -2479541605, -3938523167, -3938523167, -3581611921, 0, 0, 0]),
    (2, 52440823882, [4871033839, 2660168433, 2660168433, 1612382956, -81868414, 886449322, 886449322, -762031990, -81868414, 886449322, 886449322, -762031990, -4210458139, -4328645322, -4328645322]),
    (2, 23123601552, [4635897844, 898542713, 898542713, -2917534262, 3202594308, -2040311010, -2040311010, -2794931996, 3202594308, -2040311010, -2040311010, -2794931996, 755297417, -2740732238, -2740732238]),
    (2, 2953961076, [1967702330, 2378683688, 2378683688, 5128154546, -1890798160, 478062944, 478062944, -752666015, -1890798160, 478062944, 478062944, -752666015, -5391305110, -3182004965, -3182004965]),
    (3, 13889500126, [0, -524612489, -524612489, -2548334893, -524612489, -2548334893, -2548334893, -6400987317, 0, -414386482, -414386482, -1378998268, -414386482, -1378998268, -1378998268]),
    (3, 2478916341, [0, 438450093, 438450093, -2547350573, 438450093, -2547350573, -2547350573, -3847587396, 0, -118365673, -118365673, -3214309614, -118365673, -3214309614, -3214309614]),
    (3, 8704806069, [0, 632016493, 632016493, -409634266, 632016493, -409634266, -409634266, -3157672296, 0, -1109981368, -1109981368, -3873512087, -1109981368, -3873512087, -3873512087]),
    (3, 32201833359, [0, 823759728, -4054649153, -2042784488, 3230889425, 2563620509, -520836021, 0, 0, 617460424, -3039217990, -4171704204, 2421757566, 5235337609, -1063633405]),
    (3, 48986247386, [0, 1015647921, 1015647921, 3423760540, 1015647921, 3423760540, 3423760540, 4489482085, 0, -3011939596, -3011939596, -1002511988, -3011939596, -1002511988, -1002511988]),
    (3, 46172485536, [0, 983082392, 983082392, 128623005, 983082392, 128623005, 128623005, -3218023486, 0, -2539727941, -2539727941, -3392345692, -2539727941, -3392345692, -3392345692]),
    (3, 40809000137, [0, -1366314605, -2496882423, -3528577436, 3863197028, 2280609276, 1247968160, 0, 0, -1468035010, -2682772181, -4495768029, 4150807191, 2905729137, 1590038891]),
    (4, 9367596621, [-9666819051, -2559806521]),
    (5, 10706377652, [-7833174744, -6216218580]),
    (5, 4723473536, [-7839374261, -6208398440]),
    (6, 4043206747, [-7376495270, -6751838086]),
    (6, 23057661090, [-7523845759, -6587241076]),
]

size = int.bit_count
sets = range(15)
triples = [x for x in range(128) if size(x) == 3]


def pair(y, z):
    return min(size(y), size(z)), max(size(y), size(z)), size(y & z)


types = sorted({pair(y, z) for y, z in multisets(sets, 2)})


def orbit(x, y, z):
    # Each size travels with the intersection of the OTHER two.
    return tuple(sorted(((size(x), size(y & z)), (size(y), size(x & z)),
                         (size(z), size(x & y))))) + (size(x & y & z),)


def supports():
    yield {0: a, 7: b, 11: b, 13: b, 14: b}
    for j in (1, 2, 4, 8):
        yield {0: b, 15 ^ j: a, j: 3*b}


def local_vector(i, v):
    x = (1 << i)-1
    if i in (0, 3):
        v[0] = -sum(v[j] for j in (7, 11, 13, 14))/ratio
    for j in (1, 2, 4, 8):
        if i == 0 or x == j or x == 15 ^ j:
            v[j] = -(v[0] + ratio*v[15 ^ j])/3
    for s in supports():
        if x in s:
            require(not sum(p*v[y] for y, p in s.items()))
    return v


def vector(i, raw):
    v = [K(Q(x, SCALE)) for x in raw]
    if i < 4:
        return local_vector(i, v)
    # Scalar, centered inside, centered outside respectively.
    c, d = v
    if i == 4:
        return [c, d, c*(4/ratio-ratio)/3, -4*c/ratio]
    if i == 5:
        return [K(0), d, c, K(0)]
    require(i == 6)
    return [c, d, c*ratio/3, K(0)]


vectors = [(i, vector(i, v)) for i, w, v in SQUARES]
seed = [K(Q(w, SCALE)) for w in G_SEED + [w for i, w, v in SQUARES]]
maps = [[sum(((m >> j) & 1) << k for k, j in enumerate(p)) for m in sets]
        for p in permutations(range(4))]


@cache
def local_products(x, y, z):
    i = size(x)
    pairs = [(f[y], f[z]) for f in maps if f[x] == (1 << i)-1]
    return [(j, sum(v[s]*v[t] for s, t in pairs)/len(pairs))
            for j, (block, v) in enumerate(vectors, len(types)) if block == i]


def global_products(x, y, z):
    i, j, h = size(x & y), size(x & z), size(x & y & z)
    factors = (1, 3*h-i*j, 4*(size(y & z)-h)-(3-i)*(3-j))
    return [(k, v[i]*v[j]*factors[block-4])
            for k, (block, v) in enumerate(vectors, len(types)) if block >= 4]


def continuation(y, z):
    n, k = 4-size(y), size(z & ~y)
    t = tangent[size(y)]
    rate = Q(3*k - int(0 < k < n), 3*n)
    return 1 + 2*t - t*t*rate + Q(9, 20)*(n == 3 and k == 1)


def row(r, original):
    # Constant last. Squares enter with negative sign.
    coeff = [K(0)] * (len(seed)+1)
    for x, y, z in permutations(r):
        if original:
            coeff[-1] += 1-mu
            coeff[types.index(pair(y & ~x, z & ~x))] += 1
            terms = global_products(x, y, z)
        else:
            coeff[-1] += continuation(y, z)
            if x:
                coeff[types.index(pair(y, z))] -= 1
            terms = local_products(x, y, z)
        for j, value in terms:
            coeff[j] -= value
    return [v/6 for v in coeff]


def system():
    local = {orbit(*r): r for r in multisets(sets, 3)}
    original = {orbit(7, y, z): (7, y, z) for y, z in multisets(triples, 2)}
    require((len(types), len(local), len(original)) == (17, 65, 14))
    candidate = (7, 56, 88, 104, 112)
    forced = [{orbit(*r) for s in supports() for r in multisets(s, 3)},
              {orbit(*r) for r in multisets(candidate, 3)}]
    require([len(f) for f in forced] == [13, 5])
    for g, reps in enumerate([local, original]):
        require(forced[g] <= reps.keys())
        for key, r in reps.items():
            yield g, key in forced[g], r, row(r, g)


def dot(r, values):
    return r[-1]+sum(c*x for c, x in zip(r[:-1], values) if c)


def reconstruct(rows):
    eq = [r[:] for g, tight, rep, r in rows if tight]
    cols = []
    for j in [*range(17), 20, 19, 18, 17, *range(21, len(seed))]:
        k = len(cols)
        i = next((i for i in range(k, len(eq)) if eq[i][j]), None)
        if i is not None:
            eq[k], eq[i] = eq[i], eq[k]
            pivot(eq, k, j)
            cols.append(j)
    print("Pivots", cols)
    require(len(cols) == 16 and not any(any(r) for r in eq[16:]))
    values = seed[:]
    for r, j in zip(eq, cols):
        values[j] -= dot(r, seed)
    return values


def check():
    rows = list(system())
    values = reconstruct(rows)
    for u, v in zip(seed, values):
        require(min((u-v).lower(), (v-u).lower()) > -Q(11, 10**9))
    weights = values[len(types):]
    require(len(weights) == 38 and min(v.lower() for v in weights) > Q(67, 1000))
    print("38 weights > 67/1000, absolute seed corrections < 11 x 10^-9")
    for g, label in enumerate(("projected", "original")):
        strict = []
        zeros = 0
        for group, tight, rep, r in rows:
            if group != g:
                continue
            slack = dot(r, values)
            if tight:
                require(not slack, rep)
                zeros += 1
            else:
                strict.append((slack.lower(), rep))
        bound = min(x for x, rep in strict)
        print(label, zeros, "zero,", len(strict), "strict, minimum >=",
              (bound*10**9)//1, "x 10^-9")
        require(bound > Q(1212408, 10**9))
    print("Both cubic inequalities verified")


if __name__ == "__main__":
    check()
