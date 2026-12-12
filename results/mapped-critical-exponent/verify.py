"""Finite checks of the lower construction. Run with python3 verify.py."""
from itertools import product
from random import Random

def test(d, k, chunks):
    t = k**3
    B = "b" * t
    code = {"x":"a", "z":B*d}
    code.update({str(i):B*i+"a"*t+B*(d-i) for i in range(1,d)})
    assert all(not b.startswith(a) for a in code.values() for b in code.values() if a != b)
    total = ""
    expected = []
    for u, v in chunks:
        def encode(bits, n):
            return "".join(B*d+"a"*t+B*(d*(n+e)) for e in bits)
        P,Q = encode(u,k*k),encode(v,1)
        shift = B if d>1 else ""
        stage = (shift+P+Q)*(2*d-1)+shift+P
        assert len(stage)*d*k >= (2*d*d*k-3*d-1)*len(shift+P+Q)
        total += stage
        for r in range(1,2*d+1):
            for bits,n in [(u,k*k),(v if r<2*d else (),1)]:
                for j,e in enumerate(bits):
                    # A transition to another copy or stage adds a block for d > 1.
                    transition = (n == 1 or r == 2*d) and j == len(bits)-1
                    extra = int(d > 1 and transition)
                    phase = r % d
                    gap = n + e + (phase == 0) + (phase + extra) // d
                    expected.append((str(phase) if phase else "x"*t, gap))
    i = 0
    src = []
    while i<len(total):
        c, val = next((c,val) for c,val in code.items() if total.startswith(val,i))
        i += len(val)
        src.append(c)
    assert "".join(code[c] for c in src)==total
    word = "".join(src)
    z = 0
    for idx,(m,g) in enumerate(expected):
        z0=z
        while z<len(word) and word[z]=="z":
            z+=1
        assert 1<=z-z0<=k*k+3 and word.startswith(m,z)
        z+=len(m)
        if idx+1<len(expected):
            assert word.startswith("z"*g,z) and word[z+g]!="z"
    assert set(word[z:])=={"z"}
    assert len(word)-z == expected[-1][1]-1
    return len(expected)

rng=Random(12345)
cases=markers=0
for d in range(1,7):
    for k in [3,4]:
        for bits in product(range(2),repeat=k+1):
            markers+=test(d,k,[(bits[:1],bits[1:])])
            cases+=1
        def sample(n):
            return tuple(rng.randrange(2) for _ in range(n))
        markers+=test(d,k,[(sample(j),sample(k*j)) for j in range(1,5)])
        cases+=1
print(f"PASS: {cases} inputs, {markers} markers")
