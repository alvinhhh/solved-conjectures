"""Exhaust small games after encoding actual CNFs, merging voter events."""
from itertools import product, accumulate


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def subsets(items):
    for flags in product((0, 1), repeat=len(items)):
        yield [v for v, flag in zip(items, flags) if flag]


def example(r, variables, clauses):
    # Positive literal i denotes variable i, starting at one.
    bits = [4 << i for i in range(r)]
    M = sum(bits)
    L = 2*M + 4
    weights = []
    columns = [10**(variables+j) for j in range(len(clauses))]
    A = sum(10**i for i in range(variables)) + 4*sum(columns)
    for i in range(variables):
        for sign in (-1, 1):
            number = 10**i + sum(col*clause.count(sign*(i+1))
                                 for col, clause in zip(columns, clauses))
            weights.append(L*number + (bits[i] if i < r and sign < 0 else 0))
    weights.extend(L*c*t for c in columns for t in (1, 2))
    T, S = L*A+M, sum(weights)
    P = 2*T-S-M-1
    C = 4*(1+S+T+M+P)
    f = r+1
    D = (f+1)*C+T-1
    B = D+f*C+T
    q = 2*f+1
    require(0 < P and S < D and B == q*C+M+P+S, '0 < P and S < D and B == q*C+M+P+S')
    alice = [(sum(early), [(c, 0) for c in early+[C]*k+late])
             for early in subsets(bits)
             for k in range(q+1)
             for late in subsets([C+d for d in bits]+[C+P])
             if early or k or late]
    bob = [([(c, 1) for c in items], key)
           for items in subsets(weights) for key in (False, True) if items or key]

    def outcome(submission, reply, priority):
        row = sorted(submission + reply[0])
        events = list(zip(accumulate(c for c, _ in row), [priority]*len(row), row))
        if reply[1]:
            events.append((D, 1-priority, (D, 1)))
        left = B
        pay = [0, 0]
        for _, _, (c, who) in sorted(events):
            if c <= left:
                left -= c
                pay[who] += c
        return tuple(pay)

    valid = set(range(0, M+1, 4))
    for truth in product((False, True), repeat=variables):
        if all(any(truth[abs(t)-1] == (t > 0) for t in clause) for clause in clauses):
            valid.discard(sum(v for v, b in zip(bits, truth) if b))
    for priority in (0, 1):
        results = [[outcome(s, t, priority) for t in bob] for x, s in alice]
        best_a = [max(a for a, b in col) for col in zip(*results)]
        best_b = [max(b for a, b in row) for row in results]
        stable = {alice[i][0] for i, row in enumerate(results)
                  for j, pay in enumerate(row) if pay == (best_a[j], best_b[i])}
        require(stable == valid, (clauses, priority, stable, valid))
    print(clauses, len(alice)*len(bob), sorted(valid))


if __name__ == '__main__':
    example(1, 1, [[1]])
    example(1, 1, [[-1]])
    example(1, 1, [[1, -1]])
    example(1, 1, [[1], [-1]])
    example(1, 2, [[1, 2]])
    example(2, 2, [[1, -2]])
