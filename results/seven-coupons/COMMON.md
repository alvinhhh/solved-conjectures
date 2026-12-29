# A single comparison law for all draw counts

For i.i.d. laws invariant under permutations within each block of a fixed $3+4$ partition, [TrureTuring #47389](https://github.com/the-omega-institute/trureturing/issues/47389) proved simultaneous comparison with parameter $x=\mathbb E[|X\cap A|]/3$, where $A$ is the three-point block and $X$ is one draw. Its proof also treats prescribed intersection sizes using a separate replacement probability for each draw. The result below allows arbitrary laws.

**Theorem.** Let $y$ be any law of independent identically distributed triple draws on seven coupons. There is an $x\in I=[1/3,3/7]$ such that one fixed triple drawn with probability $x$, and the four triples disjoint from it drawn with probability $(1-x)/4$ each, give at least as high a probability of collection by **every** draw count. Unless $y$ itself has this form for some $x\in I$, the improvement is strict at every $k\ge3$.

This answers the simultaneous comparison question for $(7,4)$ in [Zderzhikov and Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38). In the notation of that question, $p=(1-x)/4$. Labels of the chosen triple can be fixed arbitrarily, since relabeling does not change the distribution of collection time. The [answer for $(7,3)$](WITNESS.md) is negative.

## Choosing the parameter

Let $X$ denote one draw. Use the following rules in order. No optimization over draw counts is needed.

1. For each triple $A$ calculate
   $s_A=\Pr(0<|X\cap A|<3)$ and $v_A=1-\mathbb E|X\cap A|/3$.
   If any $7s_A\le 2v_A$, take $x=1-v_A$ clipped to $I$.
2. For each two disjoint pairs $P,Q$ calculate
   $S=\Pr(|X\cap P|=1)+\Pr(|X\cap Q|=1)$ and $h=\mathbb E|X\cap(P\cup Q)|/4$.
   If any $S\le1/16$ or $h+S/2\le16/35$, take $x=h$ clipped to $I$.
3. Otherwise take $x=3/7$.

Any witness in the first applicable rule works. The first rule uses 35 tests, the second 105 tests. A draw splitting both pairs counts twice in $S$.

## Proof

Write $F_k(y)$ for the failure probability after $k$ draws. For the comparison law it is
$$
 f_k(x)=(1-x)^k+4((1+3x)/4)^k-3x^k-4((1-x)/4)^k,\qquad k\ge1.
$$
Indeed, failure occurs if no distinguished triple appears, or if it appears and at most one other distinct triple appears. For $k=0,1,2$ every law fails with certainty. The [near-partition lemma](ANCHOR.md) proves the first rule, including its strictness assertion.

Assume the first rule did not apply. For $k=3,4$ **every** $x\in I$ gives strict improvement. In fact $f_k$ is convex on $I$ by [the derivative calculation](ANCHOR.md), and $f_k(3/7)-f_k(1/3)$ is $19/1029$ and $1480/64827$ respectively. The [finite comparison](BALANCED.md) gives $F_k(y)>f_k(3/7)$. The [two-pair lemma, part 1](PAIRBOUND.md) proves the second rule for all $k\ge5$.

Assume neither of the first two rules applied. Use $U=7/4$ and give an omitted four-set $M$ mass $U y_{M^c}$. For $x=3/7$ the scaled failure probability is
$$
 B_k=U^k f_k(3/7)=5-3(3/4)^k-4(1/4)^k<5.
$$
The [finite comparison](BALANCED.md) now gives $U^k F_k(y)>B_k$ through $k=12$. For every $k\ge13$ consider the largest mass $w$ of omitting three specified points together.

* For $w\ge.80$ the [block estimates](BLOCKS.md) apply. The large-$w$ hypothesis there holds because multiplying both $s_A$ and $v_A$ by $U$ preserves $7s_A>2v_A$.
* For $w\le.80$ take a pair $P$ of maximum joint omission mass $a$ and then a pair $Q$ of maximum joint omission mass $b$ among the five remaining points. If $a+b\le1.90$, use the [power estimate](POWER.md).
* If $a+b\ge1.90$, use the $h,S$ of these two pairs. For each pair, its chance of being completely omitted is one minus its mean inclusion probability minus half its split probability. Thus $a+b=2U(1-h-S/4)$. This gives $h+S/4\le16/35$. Also $S\ge1/16$ since rule 2 did not apply. The [two-pair lemma, part 2](PAIRBOUND.md) gives $U^k F_k(y)>5$.

These cases prove the last rule. None changes the comparator as $k$ changes.

## Which laws are undominated?

The laws in the theorem with $x\in I$ are exactly those admitting no weak improvement at every draw count with a strict improvement at some count. Indeed $f_3$ is strictly increasing on $I$. On the other hand
$$
 \lim_{k\to\infty} f_k(x)^{1/k}=1-x\quad (x\in I).
$$
For the lower bound use the event of missing the distinguished triple. For the upper bound use $f_k(x)\le5(1-x)^k$, since $(1+3x)/4\le1-x$. Thus distinct parameters in $I$ are incomparable. Any improvement from outside this family would give an improvement from within it by the theorem, which proves the assertion.

## Verification

The argument is a written proof with finite computations. Run `python3 -IB verify.py` from this directory, or run the five individual scripts below. Only the Python standard library is needed.

| Comparison | Exact check |
|---|---|
| One triple | [anchor.py](anchor.py) |
| Two pairs | [pairbound.py](pairbound.py) |
| Draw counts 3 through 12 | [common.py](common.py) |
| Joint omission mass at least .80 | [blocks.py](blocks.py) |
| Small triple and pair masses | [power.py](power.py) |
