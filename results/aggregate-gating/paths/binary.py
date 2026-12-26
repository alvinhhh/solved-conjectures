"""Two-action uniform-discount cubic lower bound. Rewards are the negatives of the listed costs."""
from fractions import Fraction as F
from check import run, stage_check


def instance(k, theta):
    theta = F(theta)
    if not (k % 2 == 0 and k >= 2 and 0 < theta <= 1):
        raise AssertionError('binary.py failed at check 8')
    eta = theta/1000
    d = eta/(1000*k*k*100**(4*k))
    g = 1-d
    def U(j): return 1 - 4*k*j*d
    def W(i): return eta/100**i
    def w(i): return d*W(i)
    def rail(i, side): return f"rail {i} {side}"
    rows = {"sink": [("sink", 0)]}
    for side in (0, 1):
        rows[rail(0, side)] = [("sink", (1-side)*w(0))]
    for i in range(1, 4*(k-1)+1):
        for side in (0, 1):
            rows[rail(i, side)] = [
                (rail(i-1, target), w(i)*(side==target)) for target in (1, 0)]
    for j in range(1, k+1):
        l = 4*(j-1)
        R = U(j)
        B = W(l)/4
        # Q exits initially. P points to Q.
        rows[f"P{j}"] = [(f"Q{j}", d*R), (rail(l, 0), R+B)]
        rows[f"Q{j}"] = [(rail(l, 1), R+B), (f"P{j}", d*R)]
        if j < k:
            K = g**(-j-1)
            rows[f"Z{j}"] = [("sink", K*(1+3*j*d)), (f"P{j}", K*R-g*R)]
            rows[f"T{j}"] = [("sink", K*(1+j*d)), (f"Z{j}", d*K*R)]
    for label, relay in (("X","Z"), ("Y","T")):
        rows[label] = [("sink", F(1)), (f"{label}1", F(0))]
        for j in range(1, k):
            rows[f"{label}{j}"] = [(f"{relay}{j}", F(0))]
            if j+1 < k:
                rows[f"{label}{j}"].append((f"{label}{j+1}", F(0)))
    for side, label in enumerate("AB"):
        for l in range(2*k):
            i = 2*(l//4)+1+side
            r = 4*(i-1)+l%4+1
            bias = -2*d if label == "B" and l == 0 else 0
            rows[f"{label}{l}"] = [("X", bias),
                                    (f"{label}{l+1}", bias+r*d/(100*k*k))]
        rows[f"{label}{2*k}"] = [("Y", 0)]
    for l in range(k):
        rows[f"F{l}"] = [("B0", 0), ("A0", 0)]
    names = list(rows)
    ids = {name: i for i, name in enumerate(names)}
    actions = [[(ids[target], -cost, g) for target, cost in edges] for edges in rows.values()]
    if not (len(rows) == 19*k-5 and sum(map(len, actions)) == 38*k-17):
        raise AssertionError('binary.py failed at check 53')
    if not (max(map(len, actions)) == 2):
        raise AssertionError('binary.py failed at check 54')
    if not (all(len({e[0] for e in edges}) == len(edges) for edges in actions)):
        raise AssertionError('binary.py failed at check 55')
    return actions, names, d, w


def verify(k, theta, reverse=False):
    theta = F(theta)
    actions, names, d, w = instance(k, theta)
    if reverse:
        n = len(names)
        names = names[::-1]
        actions = [[(n-1-j, r, g) for j, r, g in row] for row in actions[::-1]]
    predicted = k*(k*k+4*k)+4*k-3
    trace, final = run(actions, theta, predicted+2)
    p = 0
    stage_start = 0
    for j in range(1,k+1):
        head = names.index(f"Q{j}")
        other = names.index(f"P{j}")
        event = {frozenset([(head, actions[head][-1]), (other, actions[other][0])])}
        for i in range(1,k+1):
            label = "A" if i % 2 else "B"
            l = 4*((i-1)//2)
            block = trace[p:p+k+4]
            if not ([names[s[0]] for s in block if not names[s[0]].startswith("F")] == [
                f"{label}{l+h}" for h in range(4)]):
                raise AssertionError('binary.py failed at check 78')
            if not (sorted(names[s[0]] for s in block if names[s[0]].startswith("F")) == sorted(f"F{q}" for q in range(k))):
                raise AssertionError('binary.py failed at check 80')
            for _, full, proposed, executed, delta, mass, policy, v in block:
                if not (not full and proposed == event and not executed):
                    raise AssertionError('binary.py failed at check 82')
                if not (mass == (2-d)*w(4*(j-1))/4 < theta*delta and delta > 9*d/10):
                    raise AssertionError('binary.py failed at check 83')
                if i <= k//2:
                    # These links are all still direct. Check their proposal gains explicitly.
                    untouched = [names.index(f"{s}{h}") for s in "AB"
                                 for h in range(4*((i+int(s=="A"))//2), 2*k)]
                    if not (len(untouched) >= 2*k):
                        raise AssertionError('binary.py failed at check 88')
                    for source in untouched:
                        target, reward, discount = actions[source][1]
                        if not (policy[source] == actions[source][0]):
                            raise AssertionError('binary.py failed at check 91')
                        if not (reward + discount*v[target]-v[source] > 2*delta/5):
                            raise AssertionError('binary.py failed at check 92')
            p += k+4
        anchor, full, proposed, executed, delta, mass, _, _ = trace[p]
        if not (anchor == head and full and proposed == executed == event and delta == mass):
            raise AssertionError('binary.py failed at check 95')
        if k <= 4:
            stage_check(trace[stage_start:p], trace[p][6], trace[p][7])
        stage_start = p+1
        p += 1
        if j < k:
            for _, full, proposed, executed, *_ in trace[p:p+3]:
                if not (full and not proposed and not executed):
                    raise AssertionError('binary.py failed at check 102')
            p += 3
    if not (p == len(trace) == predicted):
        raise AssertionError('binary.py failed at check 104')
    howard, hv = run(actions, theta, 4*k, rule="howard")
    anchored, av = run(actions, theta, 5*k, rule="anchored")
    if not (hv == av == final):
        raise AssertionError('binary.py failed at check 107')
    if not (len(howard) == 4*k-3 and len(anchored) == 5*k-3):
        raise AssertionError('binary.py failed at check 108')
    if not ([i+1 for i, row in enumerate(howard) if row[3]] == list(range(1, 4*k, 4))):
        raise AssertionError('binary.py failed at check 109')
    if not ([i+1 for i, row in enumerate(anchored) if row[3]] == list(range(2, 5*k, 5))):
        raise AssertionError('binary.py failed at check 110')
    return (len(actions), sum(map(len, actions)), len(trace),
            sum(not x[1] for x in trace), len(howard), len(anchored))


def thresholds(k=4):
    actions, names, d, w = instance(k, F(1))
    q = [F(1)] + [(2-d)*w(4*j)/(4*d) for j in range(k)] + [F(0)]
    counts = []
    for r in range(k+1):
        lo, hi = 10*q[r+1]/9, q[r]
        if not (0 <= lo <= hi <= 1):
            raise AssertionError('binary.py failed at check 121')
        expected = 4*k-3+(k-r)*(k*k+4*k)
        for theta in (lo, hi):
            if not theta:
                continue
            trace, _ = run(actions, theta, expected+1)
            if not (len(trace) == expected):
                raise AssertionError('binary.py failed at check 127')
            if not (sum(not step[1] for step in trace) == expected-(4*k-3)):
                raise AssertionError('binary.py failed at check 128')
            closures = [(t, names[step[0]]) for t, step in enumerate(trace)
                        if step[3]]
            if not ([t for t, _ in closures] == [
                4*j+max(0, j+1-r)*(k*k+4*k) for j in range(k)]):
                raise AssertionError('binary.py failed at check 131')
        counts.append(expected)
    return counts


def equalities():
    k = 2
    actions, names, d, w = instance(k, F(1))
    gains = [(1-d)*d-r*d/(100*k*k) for r in range(1, 4*k+1)]
    mass = (2-d)*w(0)/4
    totals = []
    for r, gain in enumerate(gains, 1):
        trace, _ = run(actions, mass/gain, 30)
        first = next(i for i, step in enumerate(trace) if step[3])
        if not (sum(names[row[0]][0] in "AB" for row in trace[:first]) == r-1):
            raise AssertionError('binary.py failed at check 146')
        if not (trace[first][4] == gain and trace[first][5] == mass):
            raise AssertionError('binary.py failed at check 147')
        totals.append(len(trace))
    if not (totals == sorted(set(totals)) and len(totals) == 4*k):
        raise AssertionError('binary.py failed at check 149')
    return totals


if __name__ == "__main__":
    for theta, k in ((F(1),2), (F(1,7),4), (F(1),6)):
        print("theta", theta, "k", k, "(n, m, gated, rejections, Howard, anchored)", verify(k, theta), flush=True)
    if not (verify(2, F(1, 10**8), reverse=True) == (33, 59, 29, 24, 5, 7)):
        raise AssertionError('binary.py failed at check 156')
    print("fixed-input threshold counts", thresholds())
    print("gate equality counts", equalities())
