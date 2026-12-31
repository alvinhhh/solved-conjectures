# A test on the ordered set of an E-unitary inverse semigroup

We give the E-unitary part of [Problem 6.3](https://arxiv.org/pdf/1503.00915v2#page=32) in terms of the group action in McAlister's representation. One test uses finite strings of meets. The other uses just two cuts. In particular we obtain an exponent criterion for actions on distributive lattices.

## The model

By McAlister's P-theorem, in the conventions of [Araújo, Kinyon and Konieczny, §4, formula (4.1)](https://arxiv.org/pdf/1810.03208#page=15), take a group $G$ acting by order automorphisms on a poset $X$. Let $Y$ be a nonempty order ideal and meet semilattice, with $GY=X$ and $Y\cap gY\ne\varnothing$ for all $g$. All E-unitary inverse semigroups and only those occur as
$$
 S=\{(A,g):A\in Y\cap gY\},\qquad
 (A,g)(B,h)=(A\wedge gB,gh),\qquad
 (A,g)^{-1}=(g^{-1}A,g^{-1}).
$$
A meet computed in any translate of $Y$ is a meet in $X$, because the translate is downward closed. We identify idempotents with their first coordinates. Theorem 4.1 in the cited paper concerns $i$-conjugacy. We study a single factor swap $P$ and its closure $P^*$, as in [the intertwiner theorem](PROOF.md).

Fix distinct $a=(A,g)$ and $b=(B,h)$. For $k$ with $g=khk^{-1}$ put $F=kB$ and
$$
 T_{[i,j]}=\bigwedge_{s=i}^j g^sT\qquad(T=A,F,\ i\le j).
$$
These meets exist. For $A$ this follows by taking the first coordinate of a positive power of $a$ and translating. For $F$ do the same with $b$ and then transport by $k$.

**The two tests.**

1. $a\,P^* b$ exactly when for some such $k$ and some $m\ge1$,
   $$
                   A_{[0,m]}\le F,\qquad F_{[-m,0]}\le A .             \tag{1}
   $$
2. $a\,P b$ exactly when for some such $k$ there are $D\in Y\cap kY$ and $E\in kY\cap gY$ satisfying
   $$
                       A=D\wedge E,\qquad F=E\wedge gD .              \tag{2}
   $$

Thus the desired class comprises precisely the triples for which passing (1) always implies passing (2). The conjugating group element may change. Equal pairs already have a reflexive step using the unit of $S^1$.

## Proof

For necessity in (1), choose a shift witness $x=(C,k)\in S$ at lag $m$ by the intertwiner theorem. Its first coordinates in the intertwining and power-support conditions give
$$
 gk=kh,\qquad A\wedge gC=C\wedge F,\qquad
 A_{[0,m-1]}\le C,\qquad F_{[-m,-1]}\le C .
$$
Indeed $r(a^m)$ is the first power segment and transporting $d(b^m)$ by $k$ gives the second. Now $A_{[0,m]}$ lies below $A\wedge gC$ and $F_{[-m,0]}$ lies below $C\wedge F$, proving (1).

Conversely set $l=g^{m+1}k$ and
$$
                     C=A_{[0,m]}\wedge F_{[0,m]} .
$$
This meet exists in $kY$ since both terms lie below $F$. Also $C\le A$ and $C\le g^m F\in lY$ by $B\in hY$, so $x=(C,l)$ is admissible. We have $gl=lh$ and
$$
 A\wedge gC=A_{[0,m+1]}\wedge F_{[1,m+1]},\qquad
 C\wedge lB=A_{[0,m]}\wedge F_{[0,m+1]} .
$$
The first meet lies below the missing $F$ by (1). The second lies below the missing $g^{m+1}A$ by translating the other inequality of (1). They are equal, giving $ax=xb$. Translating both inequalities in (1) by $g^j$ for $0\le j\le m$ gives
$$
                    A_{[0,2m]}\le C,\qquad F_{[-m,m]}\le C .
$$
These say $r(a^{2m+1})\le r(x)$ and $l\,d(b^{2m+1})\le C$, the latter equivalent to $d(b^{2m+1})\le d(x)$. Apply the intertwiner theorem.

For (2) take the two factors $(D,k)$ and $(k^{-1}E,k^{-1}g)$. The specified ideals are exactly their membership conditions. Multiplying in both orders gives the two equations and the prescribed group coordinates. Conversely every factorization giving a swap has this form, since distinct endpoints exclude the adjoined unit.

## Distributive lattices

Suppose $X=Y$ is a distributive lattice. Equation (2) implies
$$
                      A\wedge gA\le F,\qquad F\wedge g^{-1}F\le A .   \tag{3}
$$
Conversely (3) gives (2) on putting $D=A\vee g^{-1}F$ and $E=A\vee F$ and distributing. Thus the first test with $m=1$ is precisely the second.

**Corollary.** Suppose each cyclic orbit $\{g^iA:i\in\mathbb Z\}$ is finite. Then $P$ is transitive exactly when every $g$ acts with square the identity. The reverse implication needs no orbit hypothesis. This includes all actions on finite distributive lattices.

Indeed if all squares act trivially, (1) reduces to (3). For necessity, fix $A,g$ and put $B$ equal to the meet of the whole cyclic orbit. Then $(A,g)$ and $(B,g)$ are in one component by (1) with $k=1$ and $m$ sufficiently large, or are equal. If $A=B$ then $gA=A$. Otherwise transitivity gives (3) for some $k$ centralizing $g$. Here $F=kB$ is $g$-fixed and $F\le A$, hence $F\le B$. Thus $A\wedge gA=B$ is $g$-fixed for every $A$.

Apply this conclusion also to $U=A\vee gA$. The fixed meet $U\wedge gU$ contains $gA$ and therefore also $A$, so $U$ is fixed. Now $A$ and $g^2A$ have identical meets and joins with $gA$. They are equal by distributivity, since each can be recovered as its meet with the common join, expanded using the other element and $gA$.

For a permutation action on a set $\Omega$ and its induced action on $2^\Omega$, the same criterion holds **without** any orbit hypothesis. If $g^2s\ne s$, take $A=\{s,gs\}$ and $B=\varnothing$, with $h=g$. The three successive translates have empty common intersection but $gs\in A\cap gA$. Thus (1) holds at $m=2$ while (3) fails for every $k$.
