"""Finite checks for the component, cyclic-word and meander formulas."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).resolve().with_name("verify.py")))
check = base["check"]


def read_words(mate):
    """Follow top-bottom joins and matching edges alternately."""
    n = len(mate)//2
    pending = set(range(n))
    while pending:
        first = i = min(pending)
        word = []
        while True:
            pending.remove(i % n)
            word.append((i % n, 1 if i >= n else -1))
            i = mate[(i+n) % (2*n)]
            if i == first:
                break
        if sum(sign for _, sign in word) < 0:
            word = [(label, -sign) for label, sign in reversed(word)]
        yield word


def fall(signs):
    value = maximum = answer = 0
    for step in signs:
        value += step
        maximum = max(maximum, value)
        answer = max(answer, maximum-value)
    return answer


def block(n, word):
    # Select one generic perturbation with all noises positive. A base
    # greater than n separates the averages of disjoint nonempty subsets.
    scale = 4*(n+1)**(n+1)
    noisy = [sign*scale+(n+1)**label for label, sign in word]
    m = len(word)
    total = sum(noisy)
    check(total > 0, word)
    cuts = [m*sum(noisy[:j])-j*total for j in range(m)]
    check(len(set(cuts)) == m, word)
    start = cuts.index(min(cuts))
    signs = tuple(sign for _, sign in word[start:]+word[:start])
    check(all(sum(signs[:k]) >= 0 for k in range(1, m+1)), word)
    return Fraction(total, m), signs


def via_words(mate):
    n = len(mate)//2
    blocks, lam, depths = [], [], Counter()
    largest = 0
    for word in read_words(mate):
        blocks.append(block(n, word))
        signs = tuple(sign for _, sign in word)
        drift = sum(signs)
        height = fall(signs*2)
        largest = max(largest, height)
        if drift:
            lam.append(drift)
        else:
            depths[height] += 1
    path = tuple(step for _, subpath in sorted(blocks) for step in subpath)
    check(fall(path) == largest and sum(path) == sum(lam), path)
    drops = []
    while -1 in path:
        peaks = {i for i in range(len(path)-1) if path[i:i+2] == (1, -1)}
        check(peaks, path)
        drops.append(len(peaks))
        path = tuple(step for i, step in enumerate(path)
                     if i not in peaks and i-1 not in peaks)
    check(len(drops) == largest and len(path) == sum(lam), mate)
    return tuple(sorted(lam)), tuple(drops), tuple(depths[j] for j in range(1, largest+1))


def main():
    for n in range(7):
        count, active = 0, Counter()
        for mate in base["matchings"](tuple(range(2*n)), [0]*(2*n)):
            actual = base["measure"](mate)
            check(via_words(mate) == actual, n, mate, actual)
            count += 1
            lam, drops, b = actual
            if not any(b):
                active[sum(lam), drops] += 1
        check(count == factorial(2*n)//(2**n*factorial(n)))
        if n:
            walks = Counter(base["walk_profile"](path) for path in base["folded"](n-1))
            check(active == {(s+1, h): factorial(n)*a for (s, h), a in walks.items()}, n)
            check(sum(active.values()) == factorial(n)*comb(n-1, (n-1)//2), n)
        print("degree", n, "verified", count, "without zero-drift components", sum(active.values()))


if __name__ == "__main__":
    main()
