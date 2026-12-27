"""Run with python3 -IB verify.py. No external packages or input files are needed."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path


def require(ok, what):
    if not ok:
        raise ValueError(what)


def covering(rows, stats):
    """Choose one distinct point between each consecutive pair of labeled rows."""
    def check(x, y):
        p = len(y)
        require(len(x) == p == len(set(y)), "repeated connector")
        require(sorted(x) == list(range(p)), "lost or repeated label")
        require(all(w in rows[x[i]] & rows[x[(i + 1) % p]] for i, w in enumerate(y)),
                "broken incidence")

    x = [0, 1]
    y = sorted(rows[0] & rows[1])[:2]
    check(x, y)
    for z in range(2, len(rows)):
        used = set(y)
        touched = [i for i, w in enumerate(y) if w in rows[z]]
        if not touched:
            a = min(rows[z] & rows[x[0]])
            b = min((rows[z] & rows[x[1]]) - {a})
            x.insert(1, z)
            y[:1] = [a, b]
            stats["split"] += 1
        else:
            for i in touched:
                common = (rows[z] & rows[x[i]]) - used
                if common:
                    x.insert(i + 1, z)
                    y.insert(i, min(common))
                    stats["direct"] += 1
                    break
            else:
                for i, j in combinations(touched, 2):
                    common = (rows[x[i]] & rows[x[j]]) - used
                    if common:
                        x = x[:i+1] + x[j:i:-1] + [z] + x[j+1:]
                        y = y[:i] + [min(common)] + y[j-1:i:-1] + [y[i]] + y[j:]
                        stats["reverse"] += 1
                        break
                else:
                    raise ValueError("no switch")
        check(x, y)
    return [v for pair in zip(x, y) for v in pair]


def exercise_rows():
    stats = Counter()
    rng = Random(15937)
    for m in range(3, 17):
        ground = list(range(m, 3*m - 2))
        for _ in range(180):
            covering([set(rng.sample(ground, m)) for _ in range(m)], stats)
    require(min(stats["split"], stats["direct"], stats["reverse"]) > 0, "missing branch")
    print("strict row insertions", dict(stats))


def changed(cycle, retain, colour, edges, vertices, stats):
    m = len(cycle) // 2
    exterior = vertices - set(cycle)
    require(len(retain) == len(set(retain)) == m, "row count")
    require(set(retain) <= set(cycle), "row labels")
    require(len(exterior) <= 2*m-2, "column count")
    rows = [{y for y in exterior if edges(x, y) == colour} for x in retain]
    require(all(len(row) >= m for row in rows), "strict degrees")
    order = covering(rows, stats)
    new = [retain[i] if pos % 2 == 0 else i for pos, i in enumerate(order)]
    require(set(new) & set(cycle) == set(retain), "wrong intersection")
    require(len(new) == len(set(new)) == 2*m, "changed order")
    require(all(edges(x,y) == colour for x,y in zip(new, new[1:]+new[:1])), "changed color")
    return new


def exercise_colours():
    # Each run fixes a real red cycle H + J. The available columns are M + E.
    # For the two-change branch, H alternates with M on an intermediate blue
    # cycle. The retained star has its center and all its leaves in H.
    stats = Counter()
    for m in range(3, 16):
        for k in range(1, m):
            V = set(range(3*m + k - 1))
            H, J = list(range(m)), list(range(m, 2*m))
            C = H + J
            T = H[1:k+1]

            def once(x, y):
                if x > y:
                    x,y = y,x
                return y >= 2*m or x == 0 and y in J[:k]

            require(not any(once(x,y) for x,y in zip(C, C[1:]+C[:1])), "initial red cycle")
            out = changed(C, H, True, once, V, stats)
            require(0 in out and not set(out).intersection(J[:k]), "blue leaves")
            require(all(once(0, y) for y in J[:k]), "blue star")
            stats["one change"] += 1

            if 2*k < m+2:
                continue

            def twice(x, y):
                if x > y:
                    x,y = y,x
                if y < 2*m or x >= 2*m:
                    return False
                if x < m or y >= 3*m:
                    return True
                return (x-y) % m >= m-k+1

            require(not any(twice(x,y) for x,y in zip(C, C[1:]+C[:1])), "initial red cycle")
            middle = changed(C, H, True, twice, V, stats)
            kept = [0] + [i for i in middle if i != 0 and i not in T][:m-1]
            out = changed(middle, kept, False, twice, V, stats)
            require(0 in out and not set(T).intersection(out), "red leaves")
            require(len(T) == k and all(not twice(0, y) for y in T), "red star")
            stats["two changes"] += 1
    print("explicit cycle changes", dict(stats))


if __name__ == "__main__":
    exercise_rows()
    exercise_colours()
    for name in ("exchanges.py", "regular.py"):
        run_path(str(Path(__file__).resolve().with_name(name)), run_name="__main__")
