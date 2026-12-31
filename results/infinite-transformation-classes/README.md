# Counting conjugacy classes of infinite transformations

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Shift equivalence](SHIFT.md) · [Counting correction](CORRECTION.md) · [Lean coverage](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

A functional graph can acquire an entire extra component and still have homomorphisms both ways with the original graph. This distinction changes how we count infinite functional graphs. The first four equivalences in the table separate as many maps as possible, even among connected graphs in one Otto class. For Otto conjugacy itself the answer depends on cardinal arithmetic.

Let $T(X)$ be the monoid of all selfmaps of an infinite set of cardinality $\kappa$. Put $\theta=\kappa^+$, $\mathfrak c=2^{\aleph_0}$ and $\mu=\min(\kappa,\mathfrak c)$. All counts use ZFC. A connected map is one whose functional graph is connected after forgetting edge directions.

[Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, Problem 7.9](https://arxiv.org/pdf/2301.04252v3#page=51) asks for the remaining class counts on $T(X)$. We use [the definitions in §1.2 of that version](https://arxiv.org/pdf/2301.04252v3#page=3). The same question was numbered [8.11 in v2](https://arxiv.org/pdf/2301.04252v2#page=73).

| Equivalence on $T(X)$ | All classes | Classes with a connected representative |
| --- | ---: | ---: |
| Unit $\sim_u$, equivalently permutation $\sim_{bp}$ | $2^\kappa$ | $2^\kappa$ |
| Natural $\sim_n$ | $2^\kappa$ | $2^\kappa$ |
| Primary closure $\sim_p^*$ | $2^\kappa$ | $2^\kappa$ |
| Shift equivalence $\sim_w$ | $2^\kappa$ | $2^\kappa$ |
| Otto $\sim_o$, equivalently $\sim_c$ | $\theta^\mu$ | $\theta^{\aleph_0}$ |

The source already cites [Konieczny, *A new definition of conjugacy for semigroups*, Theorem 6.1](https://www.researchgate.net/publication/313825246_A_new_definition_of_conjugacy_for_semigroups) for natural conjugacy. That result already gives the unit count by containment. We retain both rows for comparison. The shift construction explains how to separate the maps even with a common Otto class and common ranks for every power. The preceding count for $\sim_c$ requires care. [The counting argument and its correction](CORRECTION.md) identify the gap after equation (5.1) of Araújo, Konieczny and Malheiro, give a range where the stated total is recovered, and explain why the two totals can differ. The connected count answers [their Problem 8.2](https://arxiv.org/pdf/1301.1568v3#page=39). The same correction covers partial transformations.

## Proof of the table

Write $x(ab)=(xa)b$. Units are precisely the permutations. Unit conjugacy gives natural conjugacy by using the conjugator and its inverse. Natural witnesses satisfy
$$
ag=gb,\quad bh=ha,\quad hag=b,\quad gbh=a.
$$
Thus $a=g(bh)$ and $b=(bh)g$, which gives one primary step. Each reversal $a=uv$, $b=vu$ is a shift equivalence of lag one via $u,v$. Shift equivalences compose by composing the forward maps in order and the backward maps in reverse order, adding the lags. Their first two equations give Otto equivalence. Finally $T(X)$ has no zero, since multiplying on the right by different constant maps gives different results. Hence
$$
\sim_{bp}=\sim_u\ \subseteq\ \sim_n\ \subseteq\ \sim_p^*\
\subseteq\ \sim_w\ \subseteq\ \sim_o=\sim_c .
$$

There are only $\kappa^\kappa=2^\kappa$ maps. [The shift construction](SHIFT.md) separates that many connected maps even within **one** Otto class, with all positive powers of full cardinal rank. It works independently in each of three families, namely a prescribed cycle length, a double ray without a cycle, and neither a cycle nor a double ray. This proves the first four rows. [The height-sequence proof](PROOF.md) proves the last row. The same first four counts hold on all partial transformations, since a shift equivalence between two total maps forces both witnessing partial maps to be total by the equations $gh=a^m$, $hg=b^m$.

## Refinements

**Prescribed number of components.** For any cardinal $1\le\delta\le\kappa$, the number of Otto classes admitting a representative with exactly $\delta$ components is
$$
\theta^{\min(\mathfrak c,\max(\delta,\aleph_0))}.
$$
This counts classes admitting such a representative, so the counts for different $\delta$ can overlap. Already maps without cycles or double rays give the formula. For the upper bound use lists of $\delta$ increasing ordinal sequences and the bound from coinitial families in [the proof](PROOF.md). The additional classes with cycles or double rays contribute at most $\mathfrak c$. For finite $\delta$, take $\delta$ disjoint copies of each connected example. For infinite $\delta$, use the binary-string construction there with $|R|=\min(\delta,\mathfrak c)$ and repeat components if needed. This gives $\kappa^{|R|}$ classes. The $\theta$ principal examples also work with $\delta$ copies, and $\theta^{|R|}=\max(\theta,\kappa^{|R|})$. Repetitions preserve the generated downset and the set has size $\kappa$.

**One-sided and one-step comparisons.** The directed relation $\sim_l$ is a preorder. For example there is a homomorphism from a right ray to a fixed point, whereas there is none back. One can repeat rays and fixed points to get size $\kappa$. Equality of principal upper sets, or of principal lower sets, is mutual comparability, hence gives exactly the Otto row. Primary conjugacy itself need not be transitive. On four points let $a$ be $3\mapsto2\mapsto1\mapsto0\mapsto0$ and send all other points to 0. Retract onto $\{0,1,2\}$ by $e$ sending all other points to 0. Then $a=ae$ is primary to $b=ea$. Similarly use the retraction $f$ onto $\{0,1\}$ with all remaining values 0. Then $b=bf$ is primary to the constant $fb$. But if $a=uv$ and $vu$ were constant, $a^2=u(vu)v$ would be constant. Thus there is no partition into primary classes. If one instead counts distinct primary neighborhoods, there are $2^\kappa$ because they contain their centers and are contained in their centers' shift classes.

**Domains of the definitions.** The inverse-semigroup relation $\sim_i$ does not apply to $T(X)$, whose distinct constant idempotents do not commute. The source defines trace on epigroups, and linear conjugacy for finite semigroups with an epigroup extension via (1.12). The full infinite $T(X)$ is not an epigroup. The map shifting a countable ray forward and fixing all other points has strictly decreasing images of its positive powers. An element of a subgroup must have the same image as its square.

If one independently extends the finite-dimensional **representation** test to this entire monoid, it gives just one class. Indeed choose two injections with disjoint images and a common right inverse. In any matrix representation their images are equal, since the common right inverse in the corner with identity $\rho(1)$ has a unique inverse there. This corner is a matrix monoid on the range of the idempotent $\rho(1)$. Given any maps $a,b$, one can postcompose the two injections by the same map to obtain $a,b$ respectively, so $\rho(a)=\rho(b)$. This observation does not extend the epigroup criterion (1.12) beyond its stated domain.

## What was checked

[LowerOrbit.lean](../../lean/LowerOrbit.lean) proves three separation results for the lower bounds on Otto classes. [The scope note](FORMAL.md) explains the parameters and the conversion to cardinal counts. The upper bounds, the ZFC cardinal calculations and the separation at finite lag are written proofs. From the `lean` directory run `lake env python3 check.py LowerOrbit`.

Run `python3 -IB verify.py` here for a finite illustration. For every ordered pair of self-maps on one to four points the [script](verify.py) compares direct enumeration of homomorphisms with the cycle divisibility criterion. A source cycle can map to any target cycle whose length divides its own. The attached trees then follow predecessors around that cycle. The script also checks an example where a fixed point absorbs a separate two-cycle.
