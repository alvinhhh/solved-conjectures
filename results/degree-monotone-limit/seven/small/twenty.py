"""The remaining 20-vertex case for saturated paths on seven vertices."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

lower = run_path(str(Path(__file__).resolve().with_name("lower.py")))


@lru_cache(128)
def prefixes(shapes):
    """At each cubic vertex, list all (length, cubic mask) lower prefixes."""
    out = []
    for k, f, kind in shapes:
        offset = len(out)
        for z in range(k):
            if kind == 'C':
                options = []
                for sign in (-1,1):
                    mask = 0
                    for r in range(k):
                        mask |= 1 << (offset + (z+sign*r)%k)
                        options.append((r+1,mask))
                out.append(options)
                continue
            left = 2 if kind == 'R' else int(f < 2)
            right = 2 if kind == 'R' else int(f == 0)
            options = []
            for start in range(k):
                lo, hi = sorted((start, z))
                extra = max(left if start == 0 else 0, right if start == k-1 else 0)
                options.append((hi-lo+1+extra, ((1 << (hi+1))-(1 << lo)) << offset))
            out.append(options)
    return out


def filters(p, g):
    d, _, leaf, b, shapes, I, _, _ = p
    E, peaks, paths, _, _, _ = g
    pref = prefixes(shapes)
    # Entries for each high endpoint and each forbidden peak.
    ways = {(i,j): [(t[0],len(t)) for t in paths if t[-1]==i and j not in t]
            for i in range(len(d)) for j in peaks if i!=j}
    equal = [(i,j) for i,j in combinations(sorted(peaks),2)
             if d[i]==d[j] and (i,j) not in E]
    def accept(a):
        orders, cap = a
        attachments = [js for group in orders for js in group]
        base = list(map(bool, cap))
        if leaf or b:
            base[-1] = 1 + bool(b)
        longest = base.copy()
        for js, options in zip(attachments, pref):
            width = max(length for length,mask in options)
            for u in js:
                if width > longest[u]:
                    longest[u] = width
        for i,j in equal:
            if (not any(longest[u]+s>=6 for u,s in ways[i,j]) and
                not any(longest[u]+s>=6 for u,s in ways[j,i])):
                return False
        required = [0]*len(d)
        offers = [[] for i in d]
        for x,js in enumerate(attachments):
            if len(js)==1:
                required[js[0]] |= 1 << x
            for i in js:
                offers[i].extend(pref[x])
        for (i,j), routes in ways.items():
            missing = required[i]
            if not missing:
                continue
            if d[i]!=4:
                return False
            for u,s in routes:
                if base[u]+s>=5:
                    missing = 0
                    break
                for length,mask in offers[u]:
                    if length+s>=5:
                        missing &= mask
                if not missing:
                    break
            if missing:
                return False
        return True
    return accept


def run():
    # Each word specifies the single high neighbor at each cubic in path order.
    expected = {
        "A A ABC BBC ACCB",
        "A B AAC BBC ACCB",
        "A B ABC BAC ACCB",
    }
    expected_shape = ((1,0,'P'),(1,0,'P'),(3,0,'P'),(3,0,'P'),(4,0,'P'))
    expected_profile = ((4,4,4),0,0,0,expected_shape,5,0,0)
    counts = [[0]*4 for _ in range(10)]
    cases = []
    for p in lower["profiles"](20,29):
        row = counts[len(p[0])]
        row[0] += 1
        for g in lower["high_graphs"](*p[:2]):
            accept = None
            for a in lower["assignments"](p,g):
                row[1] += 1
                if accept is None:
                    accept = filters(p,g)
                if accept(a):
                    row[2] += 1
                    if lower["passes"](p,g,a):
                        row[3] += 1
                        if p != expected_profile or g[0] or any(a[1]):
                            raise ValueError((p,g,a))
                        if any(len(js) != 1 for group in a[0] for js in group):
                            raise ValueError(a)
                        cases.append(" ".join("".join(chr(65+js[0]) for js in group)
                                              for group in a[0]))
    if sorted(cases) != sorted(expected):
        raise ValueError(cases)
    if tuple(map(sum,zip(*counts))) != (2545,44808,289,3):
        raise ValueError(counts)
    print("H profiles assignments filtered partial_passes")
    for h,row in enumerate(counts):
        print(h,*row)
    print("total", *map(sum,zip(*counts)))
    for case in sorted(cases):
        print(case)


if __name__ == "__main__":
    run()
