"""Finite checks of the code and stage identities. No finite test establishes ACE."""
from itertools import product

def code(d, T):
    return ['a'*i + 'b' + 'a'*(d-1-i+(d*T if i else 0)) for i in range(d)] + ['a'*d]

def build(d,T,bits):
    for i in [*range(1,d),0,*range(1,d)]:
        for j,bit in enumerate(bits):
            yield i
            yield from [d]*((0 if i else T)+bit+(i==d-1 and j==len(bits)-1))

def decode(d,T,w):
    h=code(d,T)
    while 'b' in w:
        m, i=divmod(w.index('b'),d)
        yield from [d]*m
        w=w[d*m:]
        assert w.startswith(h[i])
        yield i
        w=w[len(h[i]):]
    assert len(w)%d==0
    yield from [d]*(len(w)//d)

def check(d,T,bits):
    h=code(d,T)
    u=list(build(d,T,bits))
    out=''.join(h[i] for i in u)
    assert list(decode(d,T,out))==u
    period=''.join('b'+'a'*(d-1+d*T+d*b) for b in bits)+'a'
    assert out=='a'+period*(2*d-1)
    # Test a boundary between complete stages as well.
    assert list(decode(d,T,out+out))==u+u

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification.")
    count=0
    for d,T,j in product(range(2,9),[1,2,5,11],range(1,8)):
        for bits in product(range(2),repeat=j):
            check(d,T,bits)
            count+=1
    print(count, 'stage identities and decoding checks passed')
