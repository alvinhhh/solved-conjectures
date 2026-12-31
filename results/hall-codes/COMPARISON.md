# Comparing different projection orders

Use the notation of [the sharpness criterion](GREEDY.md). All counts
refer to complements containing zero. All groups are finite abelian.

## A commuting square

Let $H\le T\le P(H)$, $H\le K$, with $A_H\to A_K$ injective.
Put $S=T+K$, $c=[T:H]$ and $d=[K:H]$. Then
$$
 T\cap K=H,\quad [S:K]=c,\quad [S:T]=d,\quad
 S\le P(K),\quad P(S)=P(K).
$$
Indeed a nonzero element of $(T\cap K)/H$ translates a point of $A_H$
to a different point having the same image in $A_K$. Period groups
satisfy $P(H)\le P(K)$ because adding $K$ to $A+H$ preserves every
period. Adding any subgroup of periods to $K$ leaves $A+K$ unchanged.

The map $A_T\to A_S$ is injective. If $a-b=t+k$ for $a,b\in A$,
$t\in T$, $k\in K$, then $b+t$ is congruent to some $b'\in A$ modulo
$H$. Injectivity at $K$ gives $a-b'\in H$, so $a-b\in T$.

Suppose $N_K>0$. Then $N_S>0$ by period projection, $N_T\ge N_S$
by injectivity, and $N_H>0$ too. We have $s_T=d\,s_S$, and
$$
 N_H=c^{s_T-1}N_T,\qquad N_K=c^{s_S-1}N_S,\qquad
 N_H\ge c^{(d-1)s_S}N_K.                                  \tag{4}
$$

## The size of the gap

**If one series is sharp, every other series gives at most one half
of the exact count, and at most one third in a cyclic group.** This
includes partial period groups.

Compare the two lists at their first difference. If the competing
series stops at a proper subgroup $H$ of the prescribed period group
$T$, it has a next strict injection to $K$. This includes a possible
difference in the initial subgroup. Apply (4) to that injection. The
continuation contributes at most $N_K$, while sharpness would require
$N_H$. All earlier factors are exact, including the projection to $H$.

Otherwise the first difference is an injection from the same subgroup
$E$ to different kernels. The sharp one is $H=J(E)$. For the other
kernel $K$ the family $\mathcal C_K$ (pulled back to $G$) is contained
in $\mathcal C_E$. Thus $H\le J(K)=K$, where the last equality uses
its next strict period step. The inclusion is strict. Take $T=P(H)>H$
and apply (4). Injectivity from $H$ to $K$ follows from injectivity
from $E$ to $K$. Here $N_E=N_H$.

In both cases $c,d\ge2$ and $s_S\ge1$. If $G$ is cyclic then $c,d$
are coprime since $T/H$ and $K/H$ intersect trivially. Therefore
$c^{(d-1)s_S}$ is at least two, and at least three in the cyclic case.

Both constants are attained with symmetric generating neighborhoods.
Take $G=\mathbb Z_{2a}\times\mathbb Z_c$ and $A=I_a\times\mathbb Z_c$
where $I_a$ is the centered interval of odd length $a>1$. Let $T$ be
the second factor and $U=\{0,a\}\times0$. The interval in the first
factor has only one normalized complement $\{0,a\}$. The sharp series
$T<U+T<G$ gives $N_0=c$. The series $0<U<G$ gives one. Take $(a,c)=(3,2)$
for the general constant and $(5,3)$ for the cyclic constant.

## Which choices need to be compared?

Suppose from here on that $0\in A$ generates $G$. The next conclusions
apply even if no series is sharp.

**Every maximizing series uses full period groups.** At each full
stage $H=P(H)<G$, it suffices to try those $K$ minimal under inclusion
among the subgroups satisfying
$$
 H<K<P(K),\qquad A_H\to A_K\ \text{injective}.                \tag{5}
$$
In particular no test for existence of a further series is needed in
forming the minimal list. At a stage with no continuation, assign value
zero. At $G$ assign one. Otherwise maximize
$[P(K):K]^{s_{P(K)}-1}$ times the value at $P(K)$ over the minimal
choices with positive continuation value, using zero if there are none.
The initial period factor in (1) is then included. This recursion
recovers every maximizing series when a series exists, using subgroup
and step-set data alone.

Here is the exchange argument. First take the **last** incomplete period
step of a series, ending at $H<T$, with $T$ the full period group there.
It is followed by a strict injection to $K$ and the full period step
to $V=P(K)$. Use the square above to replace
$$
 H\ \longrightarrow\ K\ \longrightarrow\ V
 \quad\text{by}\quad
 H\ \longrightarrow\ T\ \longrightarrow\ S\ \longrightarrow\ V.
$$
The first new arrow extends the preceding period step and so is merged
with it. This multiplies that previous factor by $c^{s_T-1}$ since
$s_H=s_T$. The injection $T\to S$ is strict. If $S<V$ the new period
factor is $[V:S]^{s_V-1}$, with $s_V=s_S$, in place of
$[V:K]^{s_V-1}$. If $S=V$, merge the injection with the next one.
In this case $V=G$ is impossible because injectivity would make $A_T$
a singleton in the nontrivial group $G/T$, contradicting generation.
The resulting series improves the bound by precisely
$c^{(d-1)s_S}>1$. The same argument works for an incomplete initial
period.

Now suppose the series uses full periods and some injection from $E$
to $K$ has a smaller candidate $H$ satisfying (5) with $E$ in the role
of the starting stage. Insert the injection from $E$ to $H$ and write
$T=P(H)$. The injection from $H$ to $K$ still holds. Apply the same
square. The added factor is now $[T:H]^{s_T-1}$ and the same gain
results. Thus a nonminimal choice cannot maximize. Every operation
starts with an existing series, so all sizes that occur are integers.
The exchanged continuation uses full period groups throughout the
changed segment. Since every added subgroup strictly increases in the
series, the recursion terminates.

A consequence is that every maximizer follows the intrinsic test as
long as it makes strict progress. Indeed, at any full stage $E$ with
a continuation, $J(E)$ is contained in the first kernel $K$ of each
such continuation by the family argument above. If
$E<J(E)<P(J(E))$ this is itself a candidate, so maximality forces it.

## Length under the full period convention

**If a sharp series exists, every full period series has at most its
length.** More precisely every subgroup in the sharp series is contained
in the corresponding subgroup of each full competitor as long as both
lists continue.

At every stage of the sharp series **every** initial code projects to a
code, by (2) and (3). At every stage of any competing series **every**
code there lifts to at least one initial code, by the same two rules.
Suppose the current even subgroups of the sharp and competing series
are $H\le E$. They start equal. If the competitor continues to the
kernel $K$, the sharp series must also continue, since $E<G$. Each code
at $K$ is a projection of an initial code and hence a projection of a
code at $H$. Therefore $J(H)\le J(K)=K$. Taking the full period groups
preserves this inclusion. This proves the assertion by induction.

The length claim needs the full period convention. In
$\mathbb Z_{27}\times\mathbb Z_2$ take $A=\{-1,0,1\}\times\mathbb Z_2$.
Write $T$ for the second factor, $U=3\mathbb Z_{27}\times0$ and
$W=9\mathbb Z_{27}\times0$. The sharp series $T<U+T<G$ counts all
$2^8$ normalized codes because the interval of length three has only
one normalized complement in $\mathbb Z_{27}$. The longer series
$0<W<W+T<U+T<G$ is valid with a partial initial period and counts four.
