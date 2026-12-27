# How many edge suggestions suffice?

The [question in §5](https://arxiv.org/pdf/2606.16537v1#page=20) concerns a substitution in an online matching algorithm. We study the rule that fixes a maximum-cardinality $b$-matching of the type graph before the first draw, then greedily accepts feasible occurrences of its labels. The optimization can select each label at most once. Only the suggestion has capacity $b$. The output must be an ordinary matching.

In the integral-rate model, split a label of rate $r$ into $r$ unit labels and mark each occurrence uniformly and independently. The resulting sequence consists of $m$ independent draws, with replacement, from $m$ equiprobable labels. The endpoints, hence the realized offline optimum, are unchanged. Write $\mathrm{ALG}$ for the reward and $O$ for that optimum.

## Three suggestions

Choose a maximum 3-matching minimizing the sum of squared degrees. The [full argument](THREE.md) gives a polynomial construction in the expanded graph. To see how its estimates fit together, take the alternating reachability classes $A,\ldots,G$ of [§2](THREE.md#2-alternating-walks-and-the-realized-optimum), using the letters here for class sizes. Let $t$ count the triangle components consisting of three vertices of class $A$. Put
$$
 S=A+B+2C+\bigl(1-(1-1/m)^m\bigr)(D+E).
$$
Removing the edges of an offline matching incident to the inner alternating class and counting the remaining possible endpoints gives $2\mathbb E[O]\le S-\max(0,t-B)$. For the greedy side, [§§3–4](THREE.md#3-sufficient-events-for-acceptance) charge a first-arrival event and disjoint events with an earlier blocked rival. The exceptional components are evaluated as whole triangles. The [finite arithmetic](verify.py) in the local credit calculation gives
$$
 \mathbb E[\mathrm{ALG}]\ge 0.318S+0.00379(B+C-t).
$$
Subtract $0.636\mathbb E[O]$. If $t\le B$ the remaining bound is nonnegative. Otherwise it is at least $0.00379C+(0.318-0.00379)(t-B)$. Thus the ratio is at least $0.636$ for every finite horizon.

## Two suggestions

The [degree-two argument](TWO.md) resolves the best worst-case ratio for this rule. Among maximum 2-matchings minimize successively the numbers of isolates, three-vertex paths and triangles. Write $N$ for the number of vertices, $D_0=N-2\mathbb E[O]$ for the expected offline deficiency and $g=(1-e^{-3})/3$.

The [exchange and deficiency bounds](TWO.md#1-exchange-arguments) show how missing labels on short paths force unmatched vertices. [Summing greedy rewards over paths and cycles](TWO.md#3-greedy-reward-on-the-selected-components) gives $\mathbb E[\mathrm{ALG}]\ge g(N-D_0)=2g\mathbb E[O]$. Conversely the [chain of triangle blocks](TWO.md#4-a-unique-maximum-and-a-nearly-perfect-realized-optimum) forces a unique maximum 2-matching. With $k^2$ triangles the expected reward is at most $k^2(1-(1-3/m)^m)$, while the realized optimum has expectation $3k^2/2-o(k^2)$. Taking $k$ to infinity proves sharpness even with randomized preselection.

The two guarantees refer to the specified suggestion rules. The [scope and comparison with other algorithms](README.md) explain why the upper bound for two does not constrain algorithms that accept labels outside the suggestion.
