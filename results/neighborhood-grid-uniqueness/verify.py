"""Cross-check the transition lemma and the construction with exact integers.

No packages are needed. The general proof is in PROOF.md.
"""
from itertools import product, permutations


def score(cols):
    left, middle, right = map(len, cols)
    pending = sum(sum(x.startswith('A') for x in a[len(b):])
                  for a, b in zip(cols, cols[1:]))
    return 2*(left-pending) + max(middle-left, 0) + max(right-middle, 0)


def extension(cols, t, col):
    row = len(cols[col])
    for j, w in enumerate(cols):
        if j == col:
            continue
        if row >= len(w):
            if j < col and t == 'A':
                return
        elif (j < col) != (t == 'C' or w[row] == 'A'):
            return
    new = list(cols)
    new[col] += t
    return tuple(new)


def advance(cols, word, js):
    for t, j in zip(word, js):
        cols = extension(cols, t, j)
        if not cols:
            break
    return cols


def test_triples():
    # Only heights within distance three of a column top affect three
    # insertions. Test representative gaps 0,...,4 in each height order.
    # Unread neighbors of the inserted cells never affect the score change.
    checked = 0
    short = set()
    for x, y in product(range(5), repeat=2):
        for heights in set(permutations((0, x, x+y))):
            visible = [(j, i) for j in range(2)
                       for i in range(heights[j+1],
                                      min(heights[j], heights[j+1]+3))]
            for letters in product('AX', repeat=len(visible)):
                rows = [list('X'*h) for h in heights]
                for (j, i), t in zip(visible, letters):
                    rows[j][i] = t
                # The only other old entries queried are to the right of
                # new entries. Such old entries cannot be A in a valid prefix.
                s = tuple(''.join(w) for w in rows)
                for js in product(range(3), repeat=3):
                    q = advance(s, 'BAC', js)
                    if q is None:
                        continue
                    checked += 1
                    delta = score(q)-score(s)
                    assert delta >= 1
                    if delta == 1:
                        assert score(s) % 2 == 1
                        short.add(js)
    print('Local BAC transitions checked:', checked, 'short patterns:', sorted(short))
    start = ('', '', '')
    print('Equal-height ACB gains:', {js:score(q) for js in product(range(3), repeat=3)
            if (q:=advance(start,'ACB',js)) is not None})


def direct(n):
    # y is implicit in the order of arrival. Check actual x comparisons
    # against already placed entries and the n-row capacity only.
    xs = [x for i in range(1, n+1) for x in (i, 2*n+i, 2*n+1-i)]
    def visit(cols, i):
        if i == len(xs):
            return 1
        count = 0
        for j, col in enumerate(cols):
            r = len(col)
            if r == n or any(r < len(w) and (w[r]<xs[i]) != (k<j)
                             for k, w in enumerate(cols)):
                continue
            col.append(xs[i])
            count += visit(cols, i+1)
            col.pop()
        return count
    return visit([[], [], []], 0)


if __name__ == '__main__':
    test_triples()
    for n in range(1, 7):
        result = direct(n)
        assert result == 1
        print('Height',n,'stable placements:',result)
