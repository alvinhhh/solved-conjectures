"""Enumerate actual fibers and remove relations one at a time."""
from math import gcd, prod


def system(q, c):
    n = len(q)
    P = prod(q)
    s = tuple(P // t for t in q)
    F = (n - 1) * P - sum(s)
    w = tuple(2*t for t in s) + (F,)
    assert gcd(*w) == 1 and F > 0
    def one(j, k=1):
        return tuple(k if i == j else 0 for i in range(n+1))
    relations = [(one(n, 4), tuple(t-2+(n-2)*t*(j == c) for j,t in enumerate(q))+(0,))]
    for i in range(n):
        relations.append((one(i)[:-1]+(2,), tuple(t-1 if j != i else 0 for j,t in enumerate(q))+(0,)))
    for i in range(n-1):
        relations.append((one(i,q[i]),one(i+1,q[i+1])))
    return w,relations


def fiber(w, x):
    if len(w) == 1:
        if x % w[0] == 0:
            yield (x // w[0],)
        return
    for t in range(x // w[-1]+1):
        for v in fiber(w[:-1], x - t*w[-1]):
            yield v+(t,)


def connected(start, relations):
    seen, stack = {start}, [start]
    while stack:
        v = stack.pop()
        for left,right in relations:
            for a,b in [(left,right),(right,left)]:
                if all(i >= j for i,j in zip(v,a)):
                    u = tuple(i-j+k for i,j,k in zip(v,a,b))
                    if u not in seen:
                        seen.add(u)
                        stack.append(u)
    return seen


def weight(w, v):
    return sum(i*j for i,j in zip(w,v))


def main():
    cases = [(5,3),(3,7),(9,5),(7,5,3),(5,3,7),(9,5,7),(11,7,5,3),(9,5,7,11),(13,11,7,5,3)]
    count = tested = removed = 0
    for q in cases:
        for c in range(len(q)):
            w, relations = system(q,c)
            count += 1
            for a,b in relations:
                assert weight(w,a) == weight(w,b)
            for i,(a,b) in enumerate(relations):
                x = weight(w,a)
                for j in [0,*w]:
                    actual = set(fiber(w,x+j))
                    assert actual and actual == connected(next(iter(actual)),relations)
                    tested += 1
                redundant = b in connected(a,relations[:i]+relations[i+1:])
                assert redundant == (len(q) == 2 and i == len(relations)-1)
                removed += 1
    print(f"{count} systems, {tested} complete fiber checks, {removed} single deletions passed")


if __name__ == "__main__":
    main()
