#!/usr/bin/env python3
"""Finite checks for theta-palindromic theta-conjugates of nonfixed words.

Let tau be an involution on letters and theta(w) = tau applied to the reversal
of w.  Cutting w = xy after i letters gives the output theta(y)x.  A cut is
successful if its output is fixed by theta.  The statement under test is:

    a word with theta(w) != w has at most three successful cuts, hence at most
    three distinct fixed outputs, and three is attained.

The checks are finite and exact.  They do not prove the statement for all
lengths. See README.md for the coverage of each check.

Run:  python3 -IB verify.py      (or -IBO; the output is the same)
Exit status is 0 if every check passes and 1 otherwise.
"""

import sys
from itertools import combinations, product

WORD_LENGTH = 8        # every word, every alphabet, every involution
SYMBOLIC_LENGTH = 32   # every set of cuts, every alphabet, every involution
DIRECT_LENGTH = 5      # explicit alphabets, straight from the definition
DIRECT_LETTERS = 4


class CheckError(Exception):
    """A check failed, or an input is malformed."""


def require(condition, message):
    if not condition:
        raise CheckError(message)


# ---------------------------------------------------------------------------
# Direct evaluation from the definition
# ---------------------------------------------------------------------------

def check_involution(tau):
    for letter, image in tau.items():
        require(image in tau, f"tau maps {letter!r} outside the alphabet")
        require(tau[image] == letter, f"tau is not an involution at {letter!r}")


def theta(word, tau):
    for letter in word:
        require(letter in tau, f"letter {letter!r} is not in the alphabet")
    return tuple(tau[letter] for letter in reversed(word))


def output(word, tau, cut):
    require(0 <= cut <= len(word), f"cut {cut} is out of range")
    return theta(word[cut:], tau) + tuple(word[:cut])


def successes(word, tau):
    """Return {successful cut: output}, including the two end cuts."""
    found = {}
    for cut in range(len(word) + 1):
        result = output(word, tau, cut)
        if theta(result, tau) == result:
            found[cut] = result
    return found


# ---------------------------------------------------------------------------
# All words of a given length, up to renaming letters
# ---------------------------------------------------------------------------
# Lower and upper case of the same letter are exchanged; digits are fixed.
# With this coding tau is str.swapcase.

def fast_theta(word):
    return word[::-1].swapcase()


def fast_cuts(word):
    """Successful cuts of a coded word, by comparing slices.

    With t = theta(word), the output at i is t[:n-i] + word[:i], and theta of
    that output is t[n-i:] + word[i:].
    """
    n, t = len(word), fast_theta(word)
    return tuple(i for i in range(n + 1)
                 if t[:n - i] + word[:i] == t[n - i:] + word[i:])


def patterns(length):
    """Yield (word, pairs, fixed) once per word up to renaming.

    New letters appear in the order a, b, ... and 0, 1, ...; the first letter
    met from an exchanged pair is written in lower case.  Every word over
    every alphabet has exactly one such pattern.
    """
    require(0 <= length <= 10, "pattern length is outside the coded range")
    stack = [("", 0, 0)]
    while stack:
        word, pairs, fixed = stack.pop()
        if len(word) == length:
            yield word, pairs, fixed
            continue
        for k in range(pairs):
            stack.append((word + chr(97 + k), pairs, fixed))
            stack.append((word + chr(65 + k), pairs, fixed))
        for k in range(fixed):
            stack.append((word + chr(48 + k), pairs, fixed))
        stack.append((word + chr(97 + pairs), pairs + 1, fixed))
        stack.append((word + chr(48 + fixed), pairs, fixed + 1))


def renamings(pairs, fixed, all_pairs, all_fixed):
    """Number of ways to realize a pattern in a given alphabet."""
    count = 1
    for k in range(pairs):
        count *= 2 * (all_pairs - k)
    for k in range(fixed):
        count *= all_fixed - k
    return count


def downward_closure(sets):
    return {part for cuts in sets for size in range(len(cuts) + 1)
            for part in combinations(cuts, size)}


def exhaust_words(length):
    """Check all words of one length.

    Returns the number of nonfixed patterns, the largest numbers of cuts and
    of outputs, all sets of cuts that succeed together, and tallies by the
    letters used.
    """
    used, tallies, realized = {}, {}, set()
    nonfixed = most_cuts = most_outputs = 0
    for word, pairs, fixed in patterns(length):
        used[pairs, fixed] = used.get((pairs, fixed), 0) + 1
        t = fast_theta(word)
        if t == word:
            continue
        nonfixed += 1
        cuts = fast_cuts(word)
        outputs = {t[:length - i] + word[:i] for i in cuts}
        most_cuts = max(most_cuts, len(cuts))
        most_outputs = max(most_outputs, len(outputs))
        require(len(cuts) <= 3, f"{word} has {len(cuts)} successful cuts")
        require(len(outputs) <= 3, f"{word} has {len(outputs)} outputs")
        realized.add(cuts)
        key = pairs, fixed, len(cuts), len(outputs)
        tallies[key] = tallies.get(key, 0) + 1
    # The patterns must account for every word over every alphabet.  Both
    # counts are polynomials of degree at most `length` in each of all_pairs
    # and all_fixed, so agreement on this grid gives agreement everywhere.
    for all_pairs in range(length + 1):
        for all_fixed in range(length + 1):
            total = sum(count * renamings(p, f, all_pairs, all_fixed)
                        for (p, f), count in used.items())
            require(total == (2 * all_pairs + all_fixed) ** length,
                    f"pattern count is wrong at length {length}")
    return nonfixed, most_cuts, most_outputs, realized, tallies


def direct_tally(length, all_pairs, all_fixed):
    """Tally nonfixed words over one explicit alphabet from the definition."""
    size = 2 * all_pairs + all_fixed
    tau = {x: x ^ 1 if x < 2 * all_pairs else x for x in range(size)}
    check_involution(tau)
    tally = {}
    for word in product(range(size), repeat=length):
        if theta(word, tau) != word:
            found = successes(word, tau)
            key = len(found), len(set(found.values()))
            tally[key] = tally.get(key, 0) + 1
    return tally


# ---------------------------------------------------------------------------
# Symbolic check: which sets of cuts can succeed together?
# ---------------------------------------------------------------------------
# Node 2p stands for the letter w[p] and node 2p+1 for tau(w[p]).  A cut
# forces equalities between nodes, and x = y also forces tau(x) = tau(y).
# The classes of the resulting partition are the letters of the most general
# word for these cuts: any other word on which they succeed is an image of it.
# So a nonfixed word exists for the cuts iff the most general word is nonfixed.

def cut_equalities(length, cut):
    """Equalities saying that the output at this cut is fixed by theta."""
    nodes = [2 * p + 1 for p in range(length - 1, cut - 1, -1)]
    nodes += [2 * p for p in range(cut)]
    return [(nodes[k], nodes[length - 1 - k] ^ 1)
            for k in range((length + 1) // 2)]


def merge(classes, equalities):
    """Return the partition after the equalities; `classes` is not changed."""
    parent = classes[:]

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in equalities:
        for u, v in ((x, y), (x ^ 1, y ^ 1)):
            u, v = find(u), find(v)
            if u != v:
                parent[max(u, v)] = min(u, v)
    return [find(x) for x in range(len(parent))]


def is_forced_fixed(classes):
    """Do the equalities imply w[p] = tau(w[n-1-p]) for all p?"""
    last = len(classes) - 1
    return all(classes[x] == classes[last - x]
               for x in range(0, len(classes), 2))


def general_word(classes):
    """The most general word for a partition, with its letter involution."""
    tau = {classes[x]: classes[x ^ 1] for x in range(len(classes))}
    check_involution(tau)
    return tuple(classes[::2]), tau


def compatible_sets(length, limit=4):
    """Levels of cut sets that succeed together on some nonfixed word.

    Adding a cut only adds equalities, so a set can be compatible only if all
    its subsets are.  Returns a list: level k maps each compatible k-set to
    its partition.
    """
    equalities = [cut_equalities(length, cut) for cut in range(length + 1)]
    levels = [{(): list(range(2 * length))}]
    while len(levels) <= limit:
        previous, current = levels[-1], {}
        for cuts, classes in previous.items():
            for new in range(cuts[-1] + 1 if cuts else 0, length + 1):
                if any(cuts[:k] + cuts[k + 1:] + (new,) not in previous
                       for k in range(len(cuts))):
                    continue
                merged = merge(classes, equalities[new])
                if not is_forced_fixed(merged):
                    current[cuts + (new,)] = merged
        levels.append(current)
    return levels


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

SWAP_AB = {"a": "b", "b": "a", "c": "c"}
EXAMPLE = tuple("baccccbacc" * 2)     # Currie, Maity, Rampersad, Example 4.7(2)


def check_example():
    check_involution(SWAP_AB)
    require(theta(EXAMPLE, SWAP_AB) != EXAMPLE, "the example is fixed")
    found = successes(EXAMPLE, SWAP_AB)
    require(tuple(found) == (10, 14, 19), "the example has the wrong cuts")
    require(len(set(found.values())) == 3, "the example outputs are not distinct")
    print("Example (bac^4bac^2)^2, a<->b, c fixed: "
          f"{len(found)} cuts, {len(set(found.values()))} outputs")
    for cut, result in found.items():
        print(f"  cut {cut}: {''.join(result)}")


def check_words():
    tallies, realized = {}, {}
    print(f"All words of length 0..{WORD_LENGTH}, all alphabets and involutions")
    print("  length  nonfixed patterns  most cuts  most outputs")
    for length in range(WORD_LENGTH + 1):
        count, cuts, outputs, sets, tally = exhaust_words(length)
        tallies[length], realized[length] = tally, sets
        print(f"  {length:6}  {count:17}  {cuts:9}  {outputs:12}")

    alphabets = [(p, f) for p in range(DIRECT_LETTERS // 2 + 1)
                 for f in range(DIRECT_LETTERS + 1)
                 if 1 <= 2 * p + f <= DIRECT_LETTERS]
    for length in range(DIRECT_LENGTH + 1):
        for all_pairs, all_fixed in alphabets:
            expected = {}
            for (p, f, cuts, outputs), count in tallies[length].items():
                count *= renamings(p, f, all_pairs, all_fixed)
                if count:
                    key = cuts, outputs
                    expected[key] = expected.get(key, 0) + count
            require(direct_tally(length, all_pairs, all_fixed) == expected,
                    f"direct count differs at length {length}, "
                    f"{all_pairs} pairs, {all_fixed} fixed letters")
    print(f"  direct recount agrees: length 0..{DIRECT_LENGTH}, "
          f"{len(alphabets)} involution types on 1..{DIRECT_LETTERS} letters")
    return realized


def check_symbolic(realized):
    totals, first, shortest = [0] * 5, None, None
    most_outputs = 0
    for length in range(SYMBOLIC_LENGTH + 1):
        levels = compatible_sets(length)
        for size in range(1, 5):
            totals[size] += len(levels[size])
        require(not levels[4], f"four cuts are compatible at length {length}")
        if length in realized:
            symbolic = {cuts for level in levels for cuts in level}
            if is_forced_fixed(levels[0][()]):
                symbolic = set()          # only the empty word
            require(symbolic == downward_closure(realized[length]),
                    f"symbolic and word checks differ at length {length}")
        # Confirm each compatible triple on an actual word.
        for cuts, classes in levels[3].items():
            word, tau = general_word(classes)
            require(theta(word, tau) != word, f"witness for {cuts} is fixed")
            found = successes(word, tau)
            require(tuple(found) == cuts, f"witness for {cuts} has other cuts")
            most_outputs = max(most_outputs, len(set(found.values())))
            if first is None:
                first, shortest = cuts, (word, tau)
    require(first is not None, "no compatible triple was found")
    require(most_outputs == 3, "no triple gives three distinct outputs")

    word, tau = shortest
    print(f"All sets of cuts for length 0..{SYMBOLIC_LENGTH}, "
          "all alphabets and involutions")
    print("  cuts in set  sets compatible with a nonfixed word")
    for size in range(1, 5):
        print(f"  {size:11}  {totals[size]}")
    print(f"  agrees with the word check for length 0..{WORD_LENGTH}")
    print(f"  every compatible triple confirmed on a word; most outputs: "
          f"{most_outputs}")
    print(f"  shortest length with three cuts: {len(word)}, at cuts "
          f"{', '.join(map(str, first))}")


def rejected(action, *arguments):
    try:
        action(*arguments)
    except CheckError:
        return True
    return False


def check_controls():
    """Inputs that must fail, and hypotheses that must matter."""
    controls = []

    def control(name, passed):
        require(passed, f"negative control failed: {name}")
        controls.append(name)

    control("a letter map that is not an involution is rejected",
            rejected(check_involution, {"a": "b", "b": "c", "c": "a"}))
    control("a letter map leaving the alphabet is rejected",
            rejected(check_involution, {"a": "b"}))
    control("a word with an unknown letter is rejected",
            rejected(theta, ("d",), SWAP_AB))
    control("a cut outside the word is rejected",
            rejected(output, EXAMPLE, SWAP_AB, len(EXAMPLE) + 1))
    control("a false condition raises an error, also under -O",
            rejected(require, False, "expected"))

    control("the bound two is refuted by the example",
            len(successes(EXAMPLE, SWAP_AB)) > 2)
    changed = [EXAMPLE[:p] + (x,) + EXAMPLE[p + 1:]
               for p in range(len(EXAMPLE)) for x in "abc" if x != EXAMPLE[p]]
    control("each one-letter change of the example loses a cut",
            all(len(successes(word, SWAP_AB)) < 3 for word in changed))
    control("the example with the identity on letters loses a cut",
            len(successes(EXAMPLE, {x: x for x in "abc"})) < 3)

    found = successes(("c",) * 6, SWAP_AB)
    control("the fixed word c^6 has seven cuts but one output",
            len(found) == 7 and len(set(found.values())) == 1)

    length = len(EXAMPLE)
    triple = (10, 14, 19)
    classes = list(range(2 * length))
    for cut in triple:
        classes = merge(classes, cut_equalities(length, cut))
    others = [cut for cut in range(length + 1) if cut not in triple]
    control("the symbolic check accepts the example's three cuts",
            not is_forced_fixed(classes))
    control("the symbolic check rejects every fourth cut there",
            all(is_forced_fixed(merge(classes, cut_equalities(length, cut)))
                for cut in others))
    control("dropping equalities of the fourth cut makes it accept",
            any(not is_forced_fixed(merge(classes,
                                          cut_equalities(length, cut)[:1]))
                for cut in others))
    print(f"Negative controls: {len(controls)} passed")
    for name in controls:
        print(f"  {name}")


def check_primitive():
    """Test every possible restriction of a letter involution to two letters."""
    word = tuple("abbbbbabbbabbbbbabb")
    reverse = dict(zip("ab", "ab"))
    expected = {9: tuple("bbabbbbbababbbbbabb"),
                13: tuple("bbabbbabbbbbabbbabb"),
                18: tuple("babbbbbabbbabbbbbab")}
    require(successes(word, reverse) == expected, "ordinary reversal witness")
    require(len(set(expected.values())) == 3, "repeated ordinary output")
    for images in ("abcd", "bacd", "cbad", "adcb", "cdab"):
        tau = dict(zip("abcd", images))
        check_involution(tau)

        def encode(w):
            return tuple(y for x in w for y in (x, tau[x]))

        v = encode(word)
        require(len(v) == 38 and theta(v, tau) != v, "fixed or wrong length")
        for period in (2, 19):
            require(v[period:] != v[:-period], "proper power")
        actual = successes(v, tau)
        require(actual == {2 * i: encode(out) for i, out in expected.items()},
                "encoded cuts differ")
        require(len(set(actual.values())) == 3, "repeated encoded output")
    print("Primitive length-38 example passed all five letter pairings")


def main():
    if len(sys.argv) != 1:
        print("usage: python3 -IB verify.py", file=sys.stderr)
        return 2
    try:
        check_example()
        check_primitive()
        check_symbolic(check_words())
        check_controls()
    except CheckError as error:
        print(f"FAILED: {error}", file=sys.stderr)
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
