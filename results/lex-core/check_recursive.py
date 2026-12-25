"""Compare the local path algorithm with committee enumeration on strict ballots."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations


def require(condition, *data):
    if not condition:
        raise ValueError(*data)


def subsets(names):
    for size in range(1, len(names) + 1):
        yield from map(frozenset, combinations(names, size))


def recursive_top_crossing(votes, orders=None):
    """Use the definition on every candidate subset, allowing different voter orders."""
    voters = range(len(votes))
    names = votes[0]
    rank = [dict(zip(v, range(len(names)))) for v in votes]
    for ballot in votes:
        require(len(set(ballot)) == len(names) and set(ballot) == set(names))
    orders = list(permutations(voters)) if orders is None else orders
    for order in orders:
        require(sorted(order) == list(voters))
    for names_left in subsets(names):
        top = [next(x for x in ballot if x in names_left) for ballot in votes]

        def valid(order):
            for i, j, k in combinations(order, 3):
                for a in names_left:
                    if rank[i][a] < rank[i][top[j]] and rank[k][a] < rank[k][top[j]]:
                        return False
            return True

        if not any(map(valid, orders)):
            return False
    return True


def literal(votes, winners):
    """Use the entire lexicographic vector and test all affordable coalition sizes."""
    k, n = len(winners), len(votes)
    base = [tuple(a in winners for a in v) for v in votes]
    best, blocked = None, False
    for proposal in subsets(votes[0]):
        support = sum(tuple(a in proposal for a in v) > old for v, old in zip(votes, base))
        if support:
            score = k * support - n * len(proposal)
            best = score if best is None else max(best, score)
            if len(proposal) <= k * support // n:
                blocked = True
    return best, blocked


def path_score(votes, winners, history=3):
    """Use increasing comparison sets, a bounded suffix and an outsider bit."""
    names = votes[0]
    n, k = len(votes), len(winners)
    everyone = frozenset(range(n))
    rank = [dict(zip(v, range(len(names)))) for v in votes]

    @lru_cache(None)
    def prefers(a, b):
        if a is None:
            return frozenset()
        if b is None:
            return everyone
        return frozenset(i for i in everyone if rank[i][a] < rank[i][b])

    @lru_cache(None)
    def above(a, b, c):
        if b is None:
            return frozenset()
        block = prefers(b, c) - prefers(a, b)
        return frozenset(x for x in winners if block & prefers(x, b))

    @lru_cache(None)
    def extend(suffix, outsider):
        a, b = suffix[-2:]
        before = prefers(a, b)
        best = None
        for c in (*names, None):
            after = prefers(b, c)
            if not before < after:
                continue
            new = above(a, b, c)
            for i in range(history):
                new = new - above(*suffix[i:i+3])
            score = -n * len(new)
            if b not in winners:
                score += k * len(after - before) - n
            seen = outsider or b not in winners
            if c is None:
                if not seen:
                    continue
            else:
                tail = extend(suffix[1:] + (c,), seen)
                if tail is None:
                    continue
                score += tail
            if best is None or score > best:
                best = score
        return best

    values = (extend((None,) * (history + 1) + (b,), False) for b in names)
    return max((x for x in values if x is not None), default=None)


def main():
    profiles = cases = blocked = omitted = 0

    def check(votes, committees, orders=None):
        nonlocal profiles, cases, blocked, omitted
        if not recursive_top_crossing(votes, orders):
            omitted += 1
            return False
        profiles += 1
        for winners in committees:
            optimum, decision = literal(votes, winners)
            score = path_score(votes, winners)
            require(optimum == score and decision == (score is not None and score >= 0),
                    votes, winners, score, optimum, decision)
            cases += 1
            blocked += decision
        return True

    base = tuple(range(4))
    for pair in combinations_with_replacement(permutations(base), 2):
        check((base,) + pair, subsets(base))

    # In the restriction to abce the best names are a,b,c,e.
    # d beats the top of the restriction only in the two outside blocks.
    witness = ('dabce', 'bdace', 'cdeba', 'decba')
    require(check(witness, subsets(witness[0])))
    require([v.index('d') == 0 for v in witness] == [True, False, False, True])
    require(''.join(v.replace('d', '')[0] for v in witness) == 'abce')

    # A path longer than the stored suffix, with a supplied crossing order.
    names = tuple(range(8))
    votes = tuple(tuple(sorted(names, key=lambda x: abs(x-i))) for i in names)
    require(check(votes, [frozenset(names[:i]) for i in range(1, 9)] +
                  [frozenset(names[::2]), frozenset(names[1::2])], [names]))
    require(check(((0,),), [frozenset({0})]))
    print(f'{profiles} recursive profiles, {cases} committees, {blocked} blocked, '
          f'{omitted} profiles outside the domain.')


if __name__ == '__main__':
    main()
