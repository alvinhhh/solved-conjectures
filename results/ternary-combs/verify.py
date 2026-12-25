#!/usr/bin/env python3
"""Reversible digit model for the gamma ratio A347855.

Reference: Oshima et al., arXiv:2612.38078, Section 5 (alternative
combinatorial model).  For n >= 0 put

    B = [n+3j+2, n+3j+1 : j = n-1, ..., 0]    (4n-1, 4n-2, ..., n+2, n+1)
    A = [2n, 2n-1, ..., 1]

An input word is n trits together with one zero-based digit below each entry
of B: at stage j two free insertions are followed by a forced parent, which
contributes no digit.  The map `Model.forward` sends it bijectively to

    a permutation of 2n points (one digit below each entry of A),
    t = n + v3(prod B) - v3(prod A) surviving trits,
    one quotient digit per slot,

so that a(n) = 3^n prod(B) / (2n)! = 3^t prod(quotient radices), which is the
gamma ratio (4n)! G(n/3+1) / (n! (2n)! G(4n/3+1)) of Eq. (30).

Construction.  Every radix is written 3^k f with 3 not dividing f, and divmod
moves the ternary part of each digit into one ordered pool.  The 3-free
radices are insertion sorted in the divisibility lattice by the comparison
(a, b) -> (lcm(a, b), gcd(a, b)), the multiple first, exactly as `put` and
`arrange` in CombLists.lean.  Each comparison converts a digit pair
reversibly: the diagonal shift on Z_a x Z_b has gcd(a, b) cycles of length
lcm(a, b); (y - x) mod gcd names the cycle and the phase is the number of
shifts from (0, y - x mod gcd), found by the Chinese remainder theorem.  The
sorted A chain divides the sorted B chain termwise, so divmod splits each
sorted B digit into a quotient digit, which is kept, and an A digit; the A
digits are unsorted and take their ternary parts from the end of the pool.

Run `python3 -IB verify.py`; the output is identical under -O.
"""

import hashlib
import sys
from fractions import Fraction
from itertools import product
from math import factorial, gcd, prod

EXHAUSTIVE_MAX = 2
SAMPLE_MAX = 60
SAMPLES = 4


class CheckFailure(Exception):
    """A property required by the model does not hold."""


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


# ---------------------------------------------------------------- radices

def slots(n):
    """Radices of the two free insertions at each stage, last stage first."""
    return [n + 3 * j + r for j in reversed(range(n)) for r in (2, 1)]


def steps(n):
    """Radices 2n, ..., 1 of a permutation code."""
    return list(range(2 * n, 0, -1))


def split3(a):
    """Return (k, f) with a = 3^k f and 3 not dividing f."""
    k = 0
    while a % 3 == 0:
        a, k = a // 3, k + 1
    return k, a


def put(a, chain):
    """Insert a into a divisibility chain, keeping the multiple in front."""
    out = []
    for b in chain:
        g = gcd(a, b)
        out.append(a * b // g)
        a = g
    return out + [a]


def arrange(radices):
    """Insertion sort in the divisibility lattice, inserting from the right."""
    chain = []
    for a in reversed(radices):
        chain = put(a, chain)
    return chain


# ----------------------------------------------------------------- digits

def merge(a, b, x, y):
    """Z_a x Z_b -> Z_lcm x Z_gcd: (phase, cycle) of the diagonal shift."""
    g = gcd(a, b)
    cycle = (y - x) % g
    lift = (y - cycle - x) // g * pow(a // g, -1, b // g) % (b // g)
    return x + a * lift, cycle


def unmerge(a, b, phase, cycle):
    """Inverse of `merge`: shift (0, cycle) diagonally `phase` times."""
    return phase % a, (cycle + phase) % b


def sort_digits(radices, digits):
    """Carry a mixed radix word through `arrange(radices)`."""
    chain, word = [], []
    for a, x in zip(reversed(radices), reversed(digits)):
        moved, carried = [], a
        for b, y in zip(chain, word):
            phase, x = merge(carried, b, x, y)
            moved.append(phase)
            carried = gcd(carried, b)
        chain, word = put(a, chain), moved + [x]
    return word


def unsort_digits(radices, word):
    """Inverse of `sort_digits`."""
    chains = [[]]
    for a in reversed(radices):
        chains.append(put(a, chains[-1]))
    digits = []
    for a, chain in zip(radices, reversed(chains[:-1])):
        carried = [a]
        for b in chain:
            carried.append(gcd(carried[-1], b))
        x, rest = word[-1], []
        for i in reversed(range(len(chain))):
            x, y = unmerge(carried[i], chain[i], word[i], x)
            rest.append(y)
        digits.append(x)
        word = rest[::-1]
    return digits


def to_trits(value, k):
    return [value // 3 ** i % 3 for i in reversed(range(k))]


def from_trits(trits):
    value = 0
    for trit in trits:
        value = 3 * value + trit
    return value


def to_permutation(code):
    """Lehmer code with radices m, ..., 1 -> permutation of range(m)."""
    items = list(range(len(code)))
    return tuple(items.pop(c) for c in code)


def from_permutation(perm):
    items, code = list(range(len(perm))), []
    for p in perm:
        code.append(items.index(p))
        items.remove(p)
    return code


# ------------------------------------------------------------------ model

class Model:
    """The bijection for one n, with every radix made explicit."""

    def __init__(self, n, slot_radices=None, pool=True):
        self.n = n
        self.B = slots(n) if slot_radices is None else slot_radices
        self.A = steps(n)
        split = split3 if pool else (lambda a: (0, a))
        self.Bk, self.Bf = self._columns(map(split, self.B))
        self.Ak, self.Af = self._columns(map(split, self.A))
        self.NB, self.NA = arrange(self.Bf), arrange(self.Af)
        require(len(self.NA) == len(self.NB), f"n={n}: chain lengths differ")
        require(all(b % a == 0 for a, b in zip(self.NA, self.NB)),
                f"n={n}: sorted A chain does not divide sorted B chain")
        self.Q = [b // a for a, b in zip(self.NA, self.NB)]
        self.t = n + sum(self.Bk) - sum(self.Ak)
        require(self.t >= 0, f"n={n}: trit pool underflows")

    @staticmethod
    def _columns(pairs):
        pairs = list(pairs)
        return [k for k, _ in pairs], [f for _, f in pairs]

    def forward(self, trits, digits):
        """(n trits, B digits) -> (permutation, t trits, quotient digits)."""
        pool, low = list(trits), []
        for d, k, f in zip(digits, self.Bk, self.Bf):
            high, d = divmod(d, f)
            pool += to_trits(high, k)
            low.append(d)
        word = sort_digits(self.Bf, low)
        quotient = [w // a for w, a in zip(word, self.NA)]
        low = unsort_digits(self.Af, [w % a for w, a in zip(word, self.NA)])
        preserved, pool = tuple(pool[:self.t]), pool[self.t:]
        code = []
        for d, k, f in zip(low, self.Ak, self.Af):
            code.append(from_trits(pool[:k]) * f + d)
            del pool[:k]
        return to_permutation(code), preserved, tuple(quotient)

    def inverse(self, perm, trits, quotient):
        """(permutation, t trits, quotient digits) -> (n trits, B digits)."""
        pool, low = [], []
        for c, k, f in zip(from_permutation(perm), self.Ak, self.Af):
            high, c = divmod(c, f)
            pool += to_trits(high, k)
            low.append(c)
        pool = list(trits) + pool
        word = sort_digits(self.Af, low)
        word = [q * a + w for q, a, w in zip(quotient, self.NA, word)]
        low = unsort_digits(self.Bf, word)
        head, pool = pool[:self.n], pool[self.n:]
        digits = []
        for d, k, f in zip(low, self.Bk, self.Bf):
            digits.append(from_trits(pool[:k]) * f + d)
            del pool[:k]
        return tuple(head), tuple(digits)

    def input_radices(self):
        return [3] * self.n + self.B

    def output_radices(self):
        return self.A + [3] * self.t + self.Q

    def pack_input(self, word):
        return tuple(word[:self.n]), tuple(word[self.n:])

    def pack_output(self, word):
        m = len(self.A)
        return (to_permutation(word[:m]), tuple(word[m:m + self.t]),
                tuple(word[m + self.t:]))

    def output_ok(self, perm, trits, quotient):
        return (sorted(perm) == list(range(len(self.A)))
                and len(trits) == self.t and all(0 <= x < 3 for x in trits)
                and len(quotient) == len(self.Q)
                and all(0 <= x < q for x, q in zip(quotient, self.Q)))

    def input_ok(self, trits, digits):
        return (len(trits) == self.n and all(0 <= x < 3 for x in trits)
                and len(digits) == len(self.B)
                and all(0 <= x < b for x, b in zip(digits, self.B)))


def gamma_ratio(n):
    """Eq. (30): (4n)! G(n/3+1) / (n! (2n)! G(4n/3+1)), exactly.

    G(4n/3+1) / G(n/3+1) is the rational product of n/3 + j for j = 1..n.
    """
    rising = prod((Fraction(n, 3) + j for j in range(1, n + 1)), start=Fraction(1))
    return Fraction(factorial(4 * n), factorial(n) * factorial(2 * n)) / rising


# ----------------------------------------------------------------- checks

class Stream:
    """SplitMix64, for reproducible samples on every interpreter."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        mask = (1 << 64) - 1
        self.state = z = (self.state + 0x9E3779B97F4A7C15) & mask
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
        return (z ^ (z >> 31)) % bound


def check_pairs(limit=24):
    """`merge` is a bijection Z_a x Z_b -> Z_lcm x Z_gcd with inverse `unmerge`."""
    for a in range(1, limit + 1):
        for b in range(1, limit + 1):
            g = gcd(a, b)
            seen = set()
            for x in range(a):
                for y in range(b):
                    phase, cycle = merge(a, b, x, y)
                    require(0 <= phase < a * b // g and 0 <= cycle < g,
                            f"merge({a},{b}) leaves its range")
                    require(unmerge(a, b, phase, cycle) == (x, y),
                            f"unmerge({a},{b}) does not invert merge")
                    seen.add((phase, cycle))
            require(len(seen) == a * b, f"merge({a},{b}) is not injective")
    return f"all radix pairs up to {limit}"


def check_counts(log):
    """Radix products against Eq. (30), the trit bound and the 3-free factor."""
    short = []
    for n in range(SAMPLE_MAX + 1):
        m = Model(n)
        ratio = gamma_ratio(n)
        free = prod(m.Q)
        require(ratio.denominator == 1, f"n={n}: Eq. (30) is not an integer")
        require(3 ** n * prod(m.B) == factorial(2 * n) * ratio,
                f"n={n}: input count differs from (2n)! a(n)")
        require(prod(m.input_radices()) == prod(m.output_radices()),
                f"n={n}: input and output counts differ")
        require(ratio == 3 ** m.t * free, f"n={n}: a(n) != 3^t * free factor")
        require(free > 0 and free % 3 != 0,
                f"n={n}: uncoloured factor is zero or divisible by 3")
        require(m.t == n + sum(split3(b)[0] for b in m.B)
                - sum(split3(a)[0] for a in m.A), f"n={n}: wrong trit count")
        require(n % 3 == 0 or m.t >= n, f"n={n}: t < n although 3 does not divide n")
        if m.t < n:
            short.append(n)
        log.append((n, int(ratio), m.t, free))
    first = ", ".join(str(int(gamma_ratio(n))) for n in range(5))
    return (f"n=0..{SAMPLE_MAX}; a(n) = {first}, ...; "
            f"t < n only at n = {short} (all multiples of 3)")


def check_exhaustive(log):
    """Both directions on every word for n <= EXHAUSTIVE_MAX."""
    sizes = []
    for n in range(EXHAUSTIVE_MAX + 1):
        m = Model(n)
        images = set()
        for word in product(*map(range, m.input_radices())):
            source = m.pack_input(word)
            image = m.forward(*source)
            require(m.output_ok(*image), f"n={n}: forward leaves the codomain")
            require(m.inverse(*image) == source, f"n={n}: inverse o forward != id")
            images.add(image)
        total = prod(m.input_radices())
        require(len(images) == total, f"n={n}: forward is not injective")
        targets = 0
        for word in product(*map(range, m.output_radices())):
            image = m.pack_output(word)
            source = m.inverse(*image)
            require(m.input_ok(*source), f"n={n}: inverse leaves the domain")
            require(m.forward(*source) == image, f"n={n}: forward o inverse != id")
            targets += 1
        require(targets == total == factorial(2 * n) * gamma_ratio(n),
                f"n={n}: exhaustive count differs from (2n)! a(n)")
        sizes.append(total)
        log.append((n, sorted(images)))
    return f"n=0..{EXHAUSTIVE_MAX}; {sizes} words each way"


def check_parents():
    """Rotate the actual parents in the identity-permutation section."""
    stream = Stream(2160)
    count = 0
    for n in range(1, 19):
        if n % 3 == 0:
            continue
        m = Model(n)
        identity = tuple(range(2 * n))
        z = tuple(stream.below(3) for _ in range(m.t))
        w = tuple(stream.below(r) for r in m.Q)
        colors, digits = m.inverse(identity, z, w)
        require(colors == z[:n], f"n={n}: parent colors were changed")
        for i in range(n):
            rotated = list(colors)
            rotated[i] = (rotated[i] + 1) % 3
            expect = (identity, tuple(rotated) + z[n:], w)
            require(m.forward(rotated, digits) == expect,
                    f"n={n}: recoloring parent {i} changed another choice")
            count += 1
    return f"{count} single-parent rotations"


def check_samples(log):
    """Extreme and pseudo-random words in both directions for every n."""
    stream, count = Stream(347855), 0
    for n in range(SAMPLE_MAX + 1):
        m = Model(n)
        for radices, pack, there, back, ok in (
                (m.input_radices(), m.pack_input, m.forward, m.inverse, m.output_ok),
                (m.output_radices(), m.pack_output, m.inverse, m.forward, m.input_ok)):
            words = [[0] * len(radices), [r - 1 for r in radices]]
            words += [[stream.below(r) for r in radices] for _ in range(SAMPLES)]
            for word in words:
                source = pack(word)
                image = there(*source)
                require(ok(*image), f"n={n}: sample leaves its codomain")
                require(back(*image) == source, f"n={n}: sample round trip fails")
                log.append((n, source, image))
                count += 1
    return f"n=0..{SAMPLE_MAX}; {count} round trips"


# ------------------------------------------------------ negative controls

def first_failure(build):
    """Smallest n <= SAMPLE_MAX at which `build(n)` raises CheckFailure."""
    for n in range(SAMPLE_MAX + 1):
        try:
            build(n)
        except CheckFailure as failure:
            return n, str(failure)
    return None


def control_no_pool():
    """Without the trit pool the sorted chains must stop dividing."""
    return first_failure(lambda n: Model(n, pool=False))


def control_shifted_slots():
    """Slots n+3j+3, n+3j+2 (parent made free) must break the model."""
    def build(n):
        radices = [n + 3 * j + r for j in reversed(range(n)) for r in (3, 2)]
        m = Model(n, slot_radices=radices)
        require(3 ** n * prod(m.B) == factorial(2 * n) * gamma_ratio(n),
                f"n={n}: input count differs from (2n)! a(n)")
    return first_failure(build)


def control_perturbed_count():
    """Eq. (30) with a spurious factor 9^n must disagree with the model."""
    def build(n):
        m = Model(n)
        require(3 ** n * prod(m.B) == factorial(2 * n) * 9 ** n * gamma_ratio(n),
                f"n={n}: perturbed count differs")
    return first_failure(build)


def control_unsorted():
    """Without sorting, the 3-free radices of A must fail to divide those of B."""
    def build(n):
        m = Model(n)
        require(all(b % a == 0 for a, b in zip(m.Af, m.Bf)),
                f"n={n}: unsorted A radices do not divide unsorted B radices")
    return first_failure(build)


def control_plain_lift():
    """A phase lifted without the modular inverse must not be undone by `unmerge`."""
    for a in range(1, 13):
        for b in range(1, 13):
            g = gcd(a, b)
            for x in range(a):
                for y in range(b):
                    cycle = (y - x) % g
                    phase = x + a * ((y - cycle - x) // g % (b // g))
                    if unmerge(a, b, phase, cycle) != (x, y):
                        return (a, b), f"pair ({x}, {y}) is not recovered"
    return None


def control_tampered_output():
    """Changing any single output digit must change the recovered input."""
    stream = Stream(30)
    for n in range(1, 13):
        m = Model(n)
        radices = m.output_radices()
        word = [stream.below(r) for r in radices]
        source = m.inverse(*m.pack_output(word))
        for i, r in enumerate(radices):
            if r > 1:
                other = word[:i] + [(word[i] + 1) % r] + word[i + 1:]
                if m.inverse(*m.pack_output(other)) == source:
                    return None
    return 12, "every single-digit change for n=1..12 moves the preimage"


CHECKS = (
    ("digit pair conversion", check_pairs, False),
    ("counts and Eq. (30)", check_counts, True),
    ("exhaustive bijection", check_exhaustive, True),
    ("sampled round trips", check_samples, True),
    ("parent rotations", check_parents, False),
)

CONTROLS = (
    ("no trit pool", control_no_pool),
    ("shifted slots", control_shifted_slots),
    ("perturbed Eq. (30)", control_perturbed_count),
    ("unsorted radices", control_unsorted),
    ("phase without CRT inverse", control_plain_lift),
    ("tampered output", control_tampered_output),
)


def main():
    failed, log = False, []
    for name, check, logged in CHECKS:
        try:
            print(f"PASS  {name}: {check(log) if logged else check()}")
        except CheckFailure as failure:
            failed = True
            print(f"FAIL  {name}: {failure}")
    for name, control in CONTROLS:
        hit = control()
        if hit is None:
            failed = True
            print(f"FAIL  control {name}: defect was not detected")
        else:
            print(f"PASS  control {name}: detected at {hit[0]} ({hit[1]})")
    print("sha256 of transcript:", hashlib.sha256(repr(log).encode()).hexdigest())
    print("FAILED" if failed else "ALL CHECKS PASSED")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
