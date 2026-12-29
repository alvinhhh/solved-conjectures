# Randomized online matching with two choices

[Bounded-degree matching](README.md) · [Fractional matching with weights](PAIRS.md) · [Exact checks](duel_check.py)

Each arriving vertex reveals a set of at most two distinct neighbors in a finite offline set $V$. Each offline label can be taken once. The algorithm immediately takes one free neighbor or skips. All matches have value one. The entire input is fixed independently of the algorithm's coins. The benchmark $\operatorname{OPT}$ is the cardinality of a maximum matching. A guarantee $c$ means that the expected online cardinality is at least $c\operatorname{OPT}$ on each input, without an additive allowance.

The same **Half-Half** rule attains both sharp bounds below. Take a free neighbor whenever possible, using a fresh fair coin when both are free. The algorithm needs no numerical parameters. The converse bounds allow the policy to know the promises, the offline set and the horizon. Neither the eventual degrees nor an optimal matching are revealed.

## Exact size and upper bounds on size

**Theorem 1 (prescribed optimum).** Fix a positive integer $n$ and require $\operatorname{OPT}=n$. The optimal ratio is
$$
 1-\frac{D(n)}{n},\qquad w(t)=2^{1-t},
$$
where
$$
 D(1)=0,\qquad D(n)=w(n)+\max_{1\le a<n}\{D(a)+D(n-a)\}\quad(n\ge2).
$$
This holds for any fixed number of arrivals and any fixed number of offline labels, both at least $n$. It includes the promise of a perfect matching on $n$ vertices on each side. More generally, for every comparison matching of size $n$ the expected Half-Half size is at least $n-D(n)$, even if the input has a larger matching.

**Theorem 2 (upper bounds).** For any positive integer $K$, put
$$
 c_K=1-\sum_{j=1}^{K-1}2^{-(2^j+j-1)}.
$$
The optimal ratio is $c_K$ on each of the following classes and on their union.

1. Each offline label occurs in at most $K$ rows.
2. $\operatorname{OPT}<2^K$.

The obstruction uses just $2^{K-1}$ labels and the same number of rows. The first four ratios are $1,3/4,23/32,735/1024$. Thus the distinction between equality and an upper bound already matters at five. At size exactly five the loss is $D(5)=21/16$, giving $59/80$. At size at most five the worst ratio is $23/32$, attained at size four.

For any nonempty collection of positive integer upper bounds $k$ on appearances per label, $m$ on offline labels, $H$ on arrivals and $R$ on maximum matching size, the sharp ratio on their intersection is $c_K$ with
$$
 K=\min\{k,\,1+\lfloor\log_2m\rfloor,\,1+\lfloor\log_2 H\rfloor,\,1+\lfloor\log_2 R\rfloor\},
$$
omitting missing bounds. Labels and arrivals can also be fixed to exactly $m$ and $H$ when specified. Indeed, any minimizing term gives one of the two hypotheses of Theorem 2. Its obstruction fits all the bounds. Isolated labels and trailing empty rows supply any required padding.

## Prior results

[Bhangale, Chakraborty and Harsha, ISAAC 2025, §§4.1–4.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol359-isaac2025/html/LIPIcs.ISAAC.2025.13/LIPIcs.ISAAC.2025.13.html) prove optimality of the folklore Half-Half rule on unrestricted two-choice inputs and give the binary tournament obstruction. [Xu, §6.3, equation (73)](https://arxiv.org/html/2610.17545v1#S6.SS3) evaluates the same finite dyadic sum for Ranking on the layered example. The complete-tree obstruction and the limiting ratio therefore have earlier proofs. The finite guarantees here apply to **every** input under the stated promises. In particular a cap on appearances alone need not bound an exponent obtained by propagating pair probabilities along a path.

The optimization of the tree functional used below also follows from a general result of [Cleary, Fischer and St. John, Theorem 6 in the first preprint](https://arxiv.org/html/2502.12854v1#S4.SS1) ([published version](https://doi.org/10.1007/s11538-025-01522-1)). The matching argument is what connects that functional to the optimal ratio.

## Joint free events certify a matching

Fix an input. For any set $S$ of labels let $p(S)$ be the probability they are all still free, and put $q_i=p(\{i\})$. On a singleton the label becomes occupied. At a pair $\{i,j\}$ each new marginal equals $z=p(\{i,j\})/2$, using the pre-row probability. The following stronger identity is useful.

**Lemma.** If $p(S)>0$, then there is a matching of previous rows using a label set $W$ disjoint from $S$, with
$$
 p(S)=\prod_{i\in S}q_i=2^{-|W|}.
$$

Induct simultaneously over all test sets at each prefix. Initially use $W=\varnothing$. A row missing $S$ leaves all terms unchanged. A singleton meeting $S$, or a pair meeting $S$ twice, forces probability zero. For a pair that meets $S$ exactly at $i$, with other endpoint $j$, the new probability equals the old $p(S\cup\{j\})/2$. If positive, the old joint event of $i,j$ also has positive probability. By induction the old event on $S\cup\{j\}$ has product probability, as does that on $\{i,j\}$. Thus $z=q_iq_j/2$ and substitution gives the new product identity. Extend the old matching for $S\cup\{j\}$ by matching the current row to $j$. This proves the power of two and the required disjointness.

This is a statement about positive joint events. After a pair arrives, for example, its two endpoints can have positive individual free probabilities and zero joint probability.

In particular either $z=0$ or $z=qr/2$ where $q,r$ were the two marginals. They remain at most $1/2$ after a label first appears. Tracking the exact marginals is only a proof device. It gives the expected total size $A=\sum_i(1-q_i)$, which gains $q+r-2z$ at the pair and $q$ at a singleton.

## Charging only mergers

Fix the entire row sequence and a comparison matching of size $n$ before tossing the policy's coins. At each prefix let $S$ consist of its labels assigned to strictly later rows, initially all $n$ matched labels. Write $q_i$ for the free marginal, $p_{ij}$ for the joint free probability, and $V$ for the whole offline universe. Track the deficit
$$
 B = n-|S|-\sum_{j\in V\setminus S}(1-q_j).
$$
Initially it is zero and at the end it is $n$ minus the expected online size. Each $i\in S$ carries a full binary tree, initially a single leaf. Their leaf sets are disjoint, using at most $n$ leaves in total. For a tree $T$ write $t(T)$ for its number of leaves and
$$
 d(T)=\sum_{v\ {\rm internal}} w(t(T_v)),
$$
where $T_v$ is the subtree at $v$. We maintain $q_i\le w(t(T_i))$. Put aside a tree permanently when its label is removed without a merger.

* When the comparison skips, keep the trees. Occupancy can only increase, so $B$ cannot increase.
* When the comparison uses a singleton, the new marginal there vanishes. Removing the label leaves $B$ unchanged.
* When the comparison uses $i$ on a pair $\{i,j\}$ and $j$ is already outside $S$, drop the tree at $i$. Both new free marginals equal $z=p_{ij}/2$. The change of $B$ is $2z-q_j\le0$, by event inclusion. This case includes labels never used by the comparison.
* When $j$ is still in $S$, merge the two trees with a new root and attach the result to $j$. The increase of $B$ is $z$. By the joint free-event lemma above,
$$
 z\le q_iq_j/2\le w(t(T_i))w(t(T_j))/2=w(t(T_i)+t(T_j)).
$$
Thus the new root pays for the increase and preserves the invariant for the surviving tree. All other active marginals stay fixed.

Consequently the terminal deficit is at most the total internal weight of the resulting forest, including all trees put aside. Here the leaf sets of those trees partition the original $n$ leaves. Join them arbitrarily into one full binary tree, only adding positive weight. The maximum weight of such a tree is exactly $D(n)$ by the root split.

## Arbitrary tournament shape

Fix any full binary tree on $n$ distinctly labeled leaves. Process its internal nodes in a fixed order with children before parents. Present each child-survivor pair and discard one endpoint by an independent fair coin, retaining the other endpoint for the parent. Present the final survivor alone. The input is sampled independently of the policy and a perfect matching uses the discarded label at each pair and the last survivor at the singleton.

Condition on the algorithm's random tape. In the current forest of active subtrees, for every prescribed subset of positions the probability their survivors are jointly free is at least the product of $w(t)$ over those positions. The test positions are fixed in advance of the random choices. The bound is averaged over the survival coins so far. Initially this is equality. Positions untouched by a merger keep their status. For a test that includes the new position, apply the old bound to the untouched tested positions and both children. If they are all free, at least one child stays free when the pair is processed, even if the policy skips. The unrevealed coin retains a free one with probability at least $1/2$. This proves the new product bound. Similarly the discarded label is free with probability at least $w(t)$ at a merger producing $t$ leaves. It can never return. Summing these permanent losses and averaging over the private tape gives a fixed input with expected deficit at least $d(T)$. Choosing a maximizing tree proves sharpness in Theorem 1.

The proof permits exact announced size and horizon. With a larger fixed universe or horizon, pad by the same isolates or final empty rows across all branches.

A leaf can occur at most once per edge on its path to the root, plus the final singleton. A balanced tree of height $K-1$ fits both promises of Theorem 2. At the $j$th merge level it has $2^{K-1-j}$ internal vertices with $2^j$ descendant leaves each. Its loss per leaf is therefore
$$
 \sum_{j=1}^{K-1}2^{-j}w(2^j)=1-c_K.
$$
This proves the converse in Theorem 2, including $K=1$.

## Evaluating the exact-size formula

Start with $n$ copies of 1. Repeatedly replace the two smallest available sizes $a,b$ by $a+b$ and add $w(a+b)$ to the running loss. This is the greedy-from-the-bottom tree, equivalently the Huffman construction on unit weights. To see that it gives $D(n)$, apply the cited tree theorem to $f(t)=1-2^{1-t}$. This function is strictly increasing and strictly concave. Every full binary tree has $n-1$ internal vertices, so minimizing the sum of $f$ over their descendant leaf counts is the same as maximizing $d(T)$. For one leaf the answer is zero directly.

## Reserves for the two upper-bound promises

We first record a consequence of the joint-event lemma. Put $a_0=1$ and $a_{s+1}=a_s^2/2$, so $a_s=2^{1-2^s}$. On a pair where $q,r\le a_{K-1}$ and $z>0$, we get $2^{-|W|}=qr\le2^{2-2^K}$ for some matching avoiding both endpoints. Thus $|W|\ge2^K-2$. If any later row touches one endpoint, we can match the current pair to the other endpoint and that later row to the first, obtaining at least $2^K$ edges. This witness can be different from the comparison matching.

If $K=1$, the appearance promise gives disjoint rows. Under the matching-size promise a single successful match suffices. Assume $K\ge2$. Write
$$
 g_0(q)=0,\qquad g_{n+1}(q)=q^2/4+g_n(q^2/2)/2.
$$
Since $q^2/4+q^4/24\le q^2/3$, induction gives $0\le g_n(q)\le q^2/3$ on $[0,1]$, and $g_n(q)\ge q^2/4$ for $n\ge1$. Expanding the recurrence gives $1-g_{K-1}(1)=c_K$.

At previous appearance count $s\ge0$, define loss and reserve by
$$
 L_s(q)=
 \begin{cases}
 g_{\max(K-1-s,0)}(q)&q=a_s,\\
 q/4&q\ne a_s,\ K\ge3,\\
 0&q\ne a_s,\ K=2,
 \end{cases}
 \qquad T_s(q)=q-L_s(q).
$$
These definitions apply even for $s\ge K$. Every reserve starts at $c_K$ and belongs to $[q/2,q]$. It never increases because each new incident marginal is at most half its previous value. For post-pair $z\le1/2$, we have $L_u(z)\le z/4$ for every $u$.

For each prefix, every matching of it using label set $W$, and every disjoint set $S$ of labels occurring at least once in the **remaining suffix** of the fixed input, we prove
$$
 c_K(|W|+|S|)\ \le\ A+\sum_{i\in S}T_{s_i}(q_i). \tag{1}
$$
The future labels are used only to specify the tests. Initially (1) is equality. To check one step, take $S$ after the row. Restrict the comparison matching to previous rows. If the current row was matched, add just the label it uses to the preceding test. The sum of the two cardinalities stays unchanged. Thus the gain must cover the old reserve of the newly matched label if any, plus the reserve drops for incident labels in $S$.

A singleton is paid by its old marginal. For a pair, the gain covers either old reserve individually, and if $z=0$ it covers both. It remains to consider $z=qr/2>0$ with some endpoint retained in the new test. Write $s,t$ for the prior counts and let the retained endpoint have count $t$. It suffices to prove
$$
 L_s(q)+L_t(r)\ge z+L_{t+1}(z). \tag{2}
$$
Indeed this says that the gain covers both old reserves less the one new reserve. On a skip with just that endpoint retained this charges an extra old reserve. With both retained it ignores the other new reserve. Both changes only increase the charge. An empty row changes nothing.

For $K=2$ at least one endpoint is fresh. Otherwise both have previously appeared, so the appearance promise rules out a later hit. Under the matching-size promise the same conclusion follows from $q,r\le1/2=a_1$ and the lemma. If both are fresh (2) is equality. If one is fresh its loss is $1/4$, the other loss is nonnegative, $z\le1/4$ and $L_{t+1}(z)=0$.

For $K\ge3$ call a label **terminal** if its marginal equals $a_s$ at its count $s$ and $s\ge K-1$. Both endpoints cannot be terminal here. With the appearance promise neither could occur later, and with the matching-size promise the lemma again forbids a later hit. Every nonterminal label has loss at least the square of its marginal divided by four.

* Suppose one endpoint is terminal, say $q=a_s$. Then $q\le1/8$. If the partner is off the sequence, its loss $r/4$ alone dominates $5qr/8$. If it is on the sequence then $t\le K-2$, so $r\ge4q$. This follows from $a_{K-1}=a_{K-2}^2/2$ and $a_{K-2}\le1/2$. Hence $r^2/4$ alone suffices as well.
* Suppose neither is terminal and one is off the sequence, say $r\ne a_t$. It has already appeared, so $r\le1/2$. Then
$$
 64(q^2/4+r/4-5qr/8)=(4q-5r)^2+r(16-25r)\ge0.
$$
* Suppose both are on the sequence and nonterminal with different counts. Put the larger marginal first, so $q\ge2r$. Then $(q^2+r^2)/4-5qr/8=(2q-r)(q-2r)/8\ge0$.
* For equal nonterminal counts on the sequence, $s=t$, $z=a_{s+1}$ and $2L_s(a_s)=z+L_{s+1}(z)$ by the recurrence.

In the first three cases $5qr/8=z+z/4$ suffices regardless of which endpoint is retained. Thus (2) holds. This proves (1), which at the end with $S=\varnothing$ gives the guarantee.

## Verification scope

The Lean statements use a distribution on occupied sets at each prefix and a coupling across each arrival. Every legal action adds at most one currently offered label and never removes a label. An algorithm with private memory induces such laws by marginalizing its memory. Conversely one can sample the next occupied set from the conditional row of the coupling at each positive-mass state. Thus the model allows correlated decisions and voluntary skips. The upper bound in Lean uses these couplings directly and a finite average over the input coins.

Under `DegreeGap.Duel`, `exact_size` and `exact_perfect` give Theorem 1. The statements `deficit_one`, `deficit_split` and `best_split` give its recurrence, and `all_sizes` bounds loss against an arbitrary matching. The statements `closed_form`, `uniform_guarantee`, `exact_integral_pairs`, `exact_union` and `exact_bounds` cover the finite sum, policy guarantee, converse and simultaneous upper bounds in Theorem 2. The parameter in `exact_bounds` is the dyadic interval index, expressed by inequalities in place of logarithms.

The cap proof in Lean can upper-bound free marginals by the pair-product recursion even on zero joint events. The rank proof uses actual marginals and a matching witness to decide which reserves can be discarded. Both constructions implement Half-Half. The identification with the greedy tree uses the cited external theorem and is separate from the formal recurrence. The accompanying exact-arithmetic tests check finite instances.
