"""Check adjacent comparisons by direct parking, two decoders and the recurrence."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def park(a):
    free = set(range(1, len(a)+1))
    parked = []
    for x in a:
        if x in free:
            p = x
        else:
            p = max(free)
            if p <= x:
                return None
        free.remove(p)
        parked.append(p)
    return tuple(parked)


def code(a, parked):
    boundary = len(a)+1
    pairs = []
    for i, (x, p) in enumerate(zip(a, parked), 1):
        if x != p:
            boundary = p
        active = sorted(v for v in parked[:i] if v < boundary)
        pairs.append((len(active), active.index(x)+1))
    return tuple(pairs)


def decode(pairs):
    boundary = len(pairs)+1
    active, prefs, values = [], [], {}
    for i, (h, r) in enumerate(pairs):
        if h > len(active):
            check(h == len(active)+1, ("height", h, active))
            active.insert(r-1, i)
        else:
            while len(active) > h:
                boundary -= 1
                values[active.pop()] = boundary
            boundary -= 1
        prefs.append(active[r-1])
    check(boundary == len(active)+1, ("boundary", boundary, active))
    values.update({v: j for j, v in enumerate(active, 1)})
    return tuple(values[p] for p in prefs)


def matching(pairs):
    # Signed endpoints. Positive j opens the edge closed by -j.
    word, prev, closed = [], 0, 0
    for h, r in pairs:
        for _ in range(prev+1-h):
            closed += 1
            word.append(-closed)
        word.append(0)
        prev = h
    word.extend(-j for j in range(closed+1, len(pairs)+1))
    free = []
    idx = len(pairs)
    for v in range(len(word)-1, -1, -1):
        if word[v] < 0:
            free.insert(0, -word[v])
        else:
            idx -= 1
            h, r = pairs[idx]
            labels = list(range(1, h+1))
            if idx+1 < len(pairs) and pairs[idx+1][0] <= h:
                special = pairs[idx+1][1]
                labels.remove(special)
                labels.insert(0, special)
            check(len(free) == h, ("available closers", h, free))
            word[v] = free.pop(labels.index(r))
    return tuple(word)



def insertion(pairs):
    earlier = []
    height = 0
    for t, s in pairs:
        reserved = s if t == height+1 else t+1
        earlier = [x + (x >= reserved) for x in earlier]
        earlier.append(s)
        height = t
    return tuple(earlier)


def direct(n):
    if n == 0:
        return Counter({(0, 0, 0, 0): 1})
    codes = set()
    counts = Counter()
    for word in product(range(1, n+1), repeat=n):
        parked = park(word)
        if parked is None:
            continue
        pairs = code(word, parked)
        check(pairs not in codes, ("duplicate", pairs))
        codes.add(pairs)
        check(decode(pairs) == insertion(pairs) == word, ("decoders", pairs, word))
        check(pairs[0] == (1, 1) and all(1 <= r <= h for h, r in pairs),
              ("rank", pairs))
        lucky = tuple(i == j for i, j in zip(word, parked))
        check(lucky[0], ("first", word))
        events = tuple((i < j) - (i > j) for i, j in zip(word, word[1:]))
        for i, ((h, r), (t, s)) in enumerate(zip(pairs, pairs[1:])):
            check(t <= h+1 and (t == h+1) == lucky[i+1], ("lucky", word, i))
            prediction = 1 if r < s else 0 if r == s and t <= h else -1
            check(events[i] == prediction, ("comparison", word, i))
        chord = matching(pairs)
        openers = [j for j, x in enumerate(chord) if x > 0]
        for i, j in enumerate(openers[:-1]):
            check((events[i] == 0) == (chord[j+1] == -chord[j]), ("adjacency", word, i))
        counts[events.count(1), events.count(-1), events.count(0), sum(lucky)] += 1
    return counts


def recurrence(n):
    if n == 0:
        return Counter({(0, 0, 0, 0): 1})
    layer = {(1,1): Counter({(0,0,0,1):1})}
    for i in range(1, n):
        following = defaultdict(Counter)
        for t in range(1, i+2):
            for s in range(1, t+1):
                for (h, r), polynomial in layer.items():
                    if h < t-1:
                        continue
                    lucky = h == t-1
                    ascent = r<s
                    descent = r>s or (r==s and lucky)
                    for (a, d, p, l), count in polynomial.items():
                        following[t,s][a+ascent,d+descent,p+(not (ascent or descent)),l+lucky] += count
        layer = following
    return sum(layer.values(), Counter())


def evaluate(n, x, y, z, u):
    """Compute F_n at specified integer weights with row sums in O(n^3) operations."""
    if n == 0:
        return 1
    layer = [[0]*(n+1) for _ in range(n+1)]
    layer[1][1] = u
    for i in range(1,n):
        following = [[0]*(n+1) for _ in range(n+1)]
        repeats = [0]*(n+1)
        for t in range(i+1,0,-1):
            for r in range(1,i+1):
                repeats[r] += layer[t][r]
            rise = layer[t-1]
            rise_total, rep_total = sum(rise), sum(repeats)
            rise_lt = rep_lt = 0
            for s in range(1,t+1):
                following[t][s] = (
                    u*(x*rise_lt + y*(rise_total-rise_lt))
                    + x*rep_lt + z*repeats[s] + y*(rep_total-rep_lt-repeats[s]))
                rise_lt += rise[s]
                rep_lt += repeats[s]
        layer = following
    return sum(map(sum,layer))


def moment(n,k):
    numerator = sum((n-k-j)*factorial(n+j-1)//(2**j*factorial(j)) for j in range(n-k))
    check(numerator % factorial(k) == 0, ("divisibility", n, k))
    return numerator//factorial(k)



def run():
    check(park(()) == () and insertion(()) == (), "empty word")
    check(direct(0) == recurrence(0) == Counter({(0, 0, 0, 0): 1}), "empty histogram")
    check(evaluate(0, 2, 3, 5, 7) == 1, "empty weight")
    check(park((2, 2)) is None, "forbidden movement to the left")
    check(park((1, 1, 1)) == (1, 3, 2), "greatest vacancy")
    check(park((1, 1, 3)) is None, "blocked final preference")
    for n in range(1, 11):
        histogram = recurrence(n)
        if n <= 6:
            check(direct(n) == histogram, ("joint count", n))
        for x, y, z, u in [(1,1,1,1), (2,3,5,7), (-3,2,0,-1), (1,-5,2,3)]:
            predicted = sum(x**a * y**d * z**p * u**l * size
                            for (a, d, p, l), size in histogram.items())
            check(evaluate(n, x, y, z, u) == predicted, ("evaluation", n, x, y, z, u))
        total = sum(histogram.values())
        check(total == prod(range(1, 2*n, 2)), ("total", n))
        rows = [[sum(c for key, c in histogram.items() if key[j] == k)
                 for k in range(n)] for j in range(3)]
        odd = sum(Fraction(1, 2*j-1) for j in range(1, n+1))
        b = Fraction(prod(range(2, 2*n, 2)), total)
        means = [Fraction(sum(k*v for k, v in enumerate(row)), total) for row in rows]
        check(means == [(n-odd)/2, (n+odd)/2-2+b, 1-b], ("means", n))
        check(rows[0][0] == comb(2*n, n)//(n+1), ("weak decrease", n))
        check(rows[1][0] == 2**(n-1), ("weak increase", n))
        for k in range(n):
            check(moment(n, k) == sum(comb(p, k)*rows[2][p] for p in range(k, n)),
                  ("plateau moment", n, k))
        print("n =", n, "words =", total, "nonzero terms =", len(histogram))
    print("Passed", sum(n**n for n in range(1, 7)), "nonempty preference words through n = 6")
    print("Passed joint recurrence checks, plateau moments and exact means through n = 10")


if __name__ == "__main__":
    run()
