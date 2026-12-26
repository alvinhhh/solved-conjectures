# The sharp price of full association

Call a random set associated if every two increasing real functions of it have nonnegative covariance. This is a stronger reading of positive correlations than pairwise covariance.

**Theorem.** Take $n\ge2$. Let $S$ be an arbitrary random subset of $[n]$ with inclusion probabilities $p_i$, and put $g_n=1-(1-1/n)^n$. There is an associated random set $T$ with the same marginals, working simultaneously for every increasing family $\mathcal U$, such that
$$
 \Pr(T\in\mathcal U)\ge 1-\left(1-\frac{\Pr(S\in\mathcal U)}n\right)^n
 \ge g_n\Pr(S\in\mathcal U).                                                   \tag{1}
$$
The first inequality is sharp at every input probability. Consequently, the sharp unrestricted-to-associated ratio of optimal expectations for nonnegative increasing objectives is $1/g_n$, already for submodular objectives. With positive unrestricted optimum, equality holds exactly at $p_i=1/n$ for every $i$ and positive multiples of $A\mapsto\mathbf 1_{A\ne\varnothing}$.

**Proof.** Remove deterministic coordinates, restricting each event or function to their forced values. For zero or one remaining coordinate take $T=S$. For fixed $0<x\le1$ the function $1-(1-x/n)^n$ strictly decreases with the positive integer $n$ by the strict arithmetic-geometric mean inequality on $n$ copies of $1-x/n$ and one copy of $1$. Thus removal only strengthens the claim and excludes equality of the ratio at the original dimension. Assume every $p_i$ is interior.

Write $L(t)=-\log(1-t)$ for $0\le t<1$. For each nonempty atom $A$ of the input of mass $w_A$, choose $i(A)\in A$ minimizing $p_i$, breaking ties arbitrarily. Independently activate each such atom with probability $1-e^{-r_A}$, where
$$
 r_A=w_A\frac{L(p_{i(A)})}{p_{i(A)}}.
$$
Take the union of the active atoms. Its inclusion probability $p'_i$ at $i$ is at most $p_i$, since $L(t)/t$ increases by convexity and
$$
 \sum_{A\ni i} r_A\le\frac{L(p_i)}{p_i}\sum_{A\ni i}w_A=L(p_i).
$$
Finally, independently of all activations, add each coordinate with probability $(p_i-p'_i)/(1-p'_i)$ using independent bits. The resulting set $T$ has the prescribed marginals and is increasing in independent bits. Hence it is associated. Indeed, conditional on the last bit the covariance is nonnegative by induction, and the two conditional means are increasing in that bit.

If $\varnothing\in\mathcal U$, the output belongs to $\mathcal U$ surely. Otherwise let $x_i$ be the total input mass of the atoms in $\mathcal U$ assigned to $i$. Thus $0\le x_i\le p_i$ and $\sum_i x_i=x=\Pr(S\in\mathcal U)$. The activation of any of these atoms suffices. We have
$$
 \sum_{A\in\mathcal U}r_A=\sum_i x_i\frac{L(p_i)}{p_i}
 \ge \sum_i L(x_i)\ge nL(x/n).
$$
Here and below the sum over atoms omits those of mass zero. Exponentiating gives the first bound, and concavity in $x$ gives the second.

**Sharpness.** Give each singleton mass $x/n$ and the empty set mass $1-x$. Under association, the probability of the empty set is at least $\prod_i(1-p_i)$ by repeated comparison of decreasing functions, since their negatives are increasing. For the event of being nonempty this gives the reverse bound $1-(1-x/n)^n$. The independent law attains it. Take $x=1$ for the objective ratio. The indicator of nonemptiness is monotone submodular.

**Equality.** Apply (1) to all positive level sets of a nonnegative increasing function $f$ at an unrestricted optimizer. The maxima exist by compactness of the respective feasible sets. Integrating in the level gives the objective bound. If equality holds at positive optimum $M$, strict concavity in (1) implies $f(S)=M$ almost surely, since otherwise there is a positive length interval of levels with probabilities strictly between zero and one. Also $f(\varnothing)=0$, since below any positive minimum the output probability would be one. In particular the input has no empty atom.

Choose any level in $(0,M)$ at which (1) is an equality. All input atoms belong to this family, so $x=1$. Strict convexity of $L$ gives $x_i=1/n$ for all $i$, then strict increase of $L(t)/t$ gives $p_i=x_i$. Thus $\mathbb E |S|=1$ and $S$ is uniform on singletons. Every nonempty set has value at least $M$ by monotonicity. If any has larger value, the independent law, which has full support, strictly exceeds $g_nM$. This proves the characterization.

The same ratio and equality description hold, with suprema in place of maxima, for any class of admissible laws containing both the independent law and the output constructed here and requiring the lower bound on the empty-set probability. In particular one may merely require the corresponding lower bounds on joint absences for every subset of the coordinates. These comparisons explain the difference from imposing only lower bounds on joint inclusions.

## Relation to the product-law comparison

For a submodular objective the independent law already maximizes the expectation among associated laws. Indeed $\Delta_i f(X_{-i})$ is decreasing, so association gives $\mathbb E[X_i\Delta_i f]\le p_i\mathbb E[\Delta_i f]$. Replacing coordinate $i$ independently can only raise the expectation. Repeat on the remaining associated projection, averaging out the replaced coordinates. See also [Christofides and Vaggelatou](https://www.sciencedirect.com/science/article/pii/S0047259X03000642). The sharp submodular constant thus follows already from [Chekuri, Vondrák and Zenklusen, Lemma 4.10 at $b=1$](https://arxiv.org/pdf/1105.4593#page=24) and the example above. [Their Appendix B](https://arxiv.org/pdf/1105.4593#page=37) uses independent activations of whole sets.

The random union is an instance of the finite Poisson representation in [Forsström, Gantert and Steif, p. 3](https://arxiv.org/pdf/2401.13412#page=3). The independent additions just increase singleton rates. Here the rates depend on the least marginal in each atom. This gives (1) simultaneously for all increasing events with no restriction on the size of the input support. The output may depend on the input law. For two half marginals, the uniform singleton input requires output doubleton probability at most $1/4$ by (1) for the nonempty event. The equal mixture of empty and full requires at least $7/16$ by (1) for the full event. Thus marginals alone cannot specify one common output for this stronger assertion.
