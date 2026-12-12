"""Verify the two degree-23, rank-four representations and their common factor set."""
from itertools import product
from collections import Counter

cols_a = [1,2,3] + [4]*5 + [5,6] + [7]*5 + [9,9,10,10,13,13,14,14]
cols_b = [1,2,3] + [5]*5 + [4,7] + [6]*5 + [9,9,10,10,13,13,14,14]
messages = range(16)

def encode(columns, x):
    return sum(((j & x).bit_count() % 2) << i for i,j in enumerate(columns))

def f(x,y):
    a,b,c = [x >> i & 1 for i in range(3)]
    p,q,r = [y >> i & 1 for i in range(3)]
    return (a*p + b*q + a*q + a*b*r + b*c*p + c*a*q) % 2

def verify(columns):
    assert len(columns) == 23
    assert sorted(Counter(columns).values()) == [1]*5 + [2]*4 + [5]*2
    words = [encode(columns,x) for x in messages]
    assert len(set(words)) == 16
    for x in messages:
        assert words[x].bit_count() % 4 == 0
        assert f(0,x) == f(x,0) == 0
        assert f(x,x) == words[x].bit_count() // 4 % 2
    for x,y in product(messages, repeat=2):
        assert words[x^y] == words[x] ^ words[y]
        assert (words[x] & words[y]).bit_count() % 2 == 0
        assert f(x,y) ^ f(y,x) == (words[x] & words[y]).bit_count() // 2 % 2
    for x,y,z in product(messages, repeat=3):
        parity = (words[x] & words[y] & words[z]).bit_count() % 2
        assert f(x,y) ^ f(x^y,z) ^ f(y,z) ^ f(x,y^z) == parity
        assert f(x,y) ^ f(z,x) ^ f(x^y,z^x) == f(y,z) ^ f(x,y^z) ^ f(x^y^z,x)
    assert (words[1] & words[2] & words[4]).bit_count() % 2 == 1
    print("Generator rows", [words[i] for i in [1,2,4,8]])
    w = [v.bit_count() for v in words]
    print("Weights", w)
    return w

wa, wb = verify(cols_a), verify(cols_b)
assert 4 in wa and 4 not in wb
assert all((x-y)%8 == 0 for x,y in zip(wa,wb))
print("Verified 16 words and 4096 triples for each code. Only A has weight four.")
