"""Exact finite verification of the five-coordinate example in EQUALITY.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations



def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


N = "hjkia"
sets = [frozenset(C) for r in range(6) for C in combinations(N, r)]
p = {x: Q(1, 2) if x in "hjk" else Q(1, 4) for x in N}


def law(**counts):
    return Counter({frozenset(key): n for key, n in counts.items()})


S = law(ik=1, ja=1, hk=1, hj=1)
T = law(ik=2, ja=2, hk=2, hj=2, hjk=1, hjki=1, hjka=1, hjkia=1)
T[frozenset()] = 4
V = T.copy()
V.subtract(law(hjki=1, ik=1))
V[frozenset()] -= 1
V.update(law(hi=1, jik=1, k=1))


def R(L, A):
    return Q(sum(n for X, n in L.items() if set(A) <= X), sum(L.values()))


def f(X):
    return max(int("k" in X), Q(3, 2) * (set("hi") <= X),
               2 * any(Y <= X for Y in S))


def g(X):
    h, j, k, i, a = [int(x in X) for x in N]
    return h + (1-h)*a + max(j, k) + i*Q(1, 2) + (Q(1, 2)-h)*i*k


def mean(L):
    return sum(n*f(X) for X, n in L.items()) / Q(sum(L.values()))


def product(A):
    value = Q(1)
    for x in A:
        value *= p[x]
    return value


for L in (S, T, V):
    require(min(L.values()) >= 0 and all(X <= set(N) for X in L))
    require(all(R(L, x) == p[x] for x in N))
for X in sets:
    require(0 <= f(X) <= min(g(X), 2))
    require(R(V, X) >= product(X))
    for Y in sets:
        require(not (X <= Y) or f(X) <= f(Y))
        require(R(T, X | Y) >= R(T, X)*R(T, Y))
require((mean(S), mean(T), mean(V)) == (2, Q(3, 2), Q(49, 32)))
require(R(V, "hik") == Q(1, 16) < R(V, "h")*R(V, "ik") == Q(3, 32))
require(f({"i"}) + f({"k"}) < f({"i", "k"}))
print("All exact checks passed. E_S, E_T, E_V =", mean(S), mean(T), mean(V))
