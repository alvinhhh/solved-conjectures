"""Compare all small Max-Cut instances to literal interval elections."""

from itertools import combinations


def require(ok, *details):
    if not ok:
        raise ValueError(*details)


def interval(left, right):
    """Candidates between boundaries left and right on the axis."""
    require(0 <= left < right)
    return (1 << right) - (1 << left)


def election(order, edges, target):
    r, e = order + 2, len(edges)
    end = 2 * r
    bars = [3 + 2*i for i in range(order)]
    winners = (1 << 0) | (1 << (end-1)) | interval(end, end+2)
    for p in bars[:-1]:
        winners |= 1 << p
    weight = 4*e + 1
    ballots = []
    for p in bars:
        ballots.extend([(interval(1, p), weight), (interval(p, end-1), weight)])
    for i, j in edges:
        a, b = bars[i], bars[j]
        ballots.extend([(interval(a, b), 2), (interval(0, a), 1), (interval(b, end), 1)])
    goal = 2*order*weight + e + target
    quota = 2*order*weight + 4*e + 1
    ballots.extend([(interval(0, end), r*quota-goal), (interval(end, end+2), 1+goal)])
    require(winners.bit_count() == r+1 and all(w > 0 for _, w in ballots))
    require(sum(w for _, w in ballots) == (r+1)*quota)
    return end+2, winners, ballots


def blocks(names, winners, ballots):
    """Count strict supporters of every nonempty proposal of size at most k."""
    k = winners.bit_count()
    n = sum(w for _, w in ballots)
    data = [(v, (v & winners).bit_count(), w) for v, w in ballots]
    count = 0
    for t in range(1, 1 << names):
        size = t.bit_count()
        if size <= k:
            voters = sum(w for v, old, w in data if (v & t).bit_count() > old)
            count += k*voters >= n*size
    return count


def cut(order, edges):
    return max(sum(((x >> u) ^ (x >> v)) & 1 for u, v in edges)
               for x in range(1 << order))


def main():
    graphs = cases = yes = 0
    for order in range(2, 5):
        possible = list(combinations(range(order), 2))
        for e in range(1, len(possible)+1):
            for edges in combinations(possible, e):
                graphs += 1
                optimum = cut(order, edges)
                for target in range(1, e+1):
                    count = blocks(*election(order, edges, target))
                    require((count > 0) == (optimum >= target), edges, target, count)
                    yes += count > 0
                    cases += 1
    require(0 < yes < cases)
    print(f'{graphs} graphs, {cases} elections, {yes} blocked, {cases-yes} stable.')


if __name__ == '__main__':
    main()
