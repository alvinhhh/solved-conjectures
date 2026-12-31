# Finite matrices and the exact cost of a factor swap chain

Work on one finite-dimensional space over an arbitrary field $F$. Write a linear map $a$ in its Fitting decomposition
$$
                     a=\alpha\oplus N,
$$
where $\alpha$ acts invertibly on the stable image and $N$ is nilpotent on the stable kernel. These are the image and kernel of a sufficiently high power. Indeed, stabilization makes that power bijective on its image, so the two spaces intersect trivially and their dimensions sum to the ambient dimension. Let $\ell_1\ge\ell_2\ge\cdots$ be the nilpotent Jordan block lengths of $N$, padded by zeros. For $b$ use $\beta,M,k_i$ respectively.

The following summarizes the internal tests of [Problem 7.11](https://arxiv.org/pdf/2301.04252v3#page=51). Similarity of invertible parts is ordinary linear isomorphism of the restricted operators, including their full elementary divisors. It can be tested over $F$ itself.

| Relation | Test |
| --- | --- |
| Left, Otto | Always, using zero maps |
| Unit, c, natural, linear | $\alpha,\beta$ similar and $\ell_i=k_i$ for every $i$ |
| Primary | $\alpha,\beta$ similar and $\lvert\ell_i-k_i\rvert\le1$ for every $i$ |
| Transitive closure of primary, shift, trace | $\alpha,\beta$ similar |

For the one-step result see [Flanders](https://doi.org/10.1090/S0002-9939-1951-0044493-X) and [Lippert and Strang, Theorem 3.3 and Corollary 3.4](https://journals.uwyo.edu/index.php/ela/article/download/627/627/627#page=6). The transitive-closure result is [Kudryavtseva and Mazorchuk, Theorem 1](https://arxiv.org/pdf/math/0510624), also [Kudryavtseva, Theorem 7](https://arxiv.org/pdf/math/0605698). For graph distance under factor swaps compare [Leroy and Abdi, §3](https://arxiv.org/pdf/2105.02049#page=9), who obtain the nilpotent distance to zero and the diameter. Here we give the pairwise distance together with the least shift lag and the prescribed-witness result.

For rational matrices, [Boyle, §1, p. 368](https://doi.org/10.1017/S0143385700002510) records the agreement of shift and strong shift equivalence and the classification by Jordan form away from zero. In that setting the intermediate sizes may vary. For complex matrices of the same size, [De Terán, Lippert, Nakatsukasa and Noferini, Corollary 3.6](https://doi.org/10.1016/j.laa.2013.11.026) already give the two-step test. The nonzero Jordan data must agree and the padded block lengths at zero must differ by at most two in each position. The length argument below keeps the size fixed at every step and also treats prescribed maps.

## The similarity row

For linear maps the sole named constant is zero, so the [admissible image maps](PROOF.md) are exactly the injective linear intertwiners. In finite dimensions mutual injections give an isomorphism, as do mutual surjections in the opposite convention. On passing to the image, each nilpotent block loses one point and disappears if it was a singleton. The remaining block sizes recover all original sizes at least two, by adding one to each. The common ambient dimension and the dimension of the stable part determine the missing number of singletons. Thus natural and c-conjugacy are both similarity. For linear conjugacy use the [rank and trace test](STABLE.md). The successive drops
$$
                \operatorname{rank}a^{j-1}-\operatorname{rank}a^j
                         =\#\{i:\ell_i\ge j\},\qquad j\ge1,
$$
recover the same partition. Unit conjugacy is similarity by definition.

## Prescribed lengths

For $m\ge1$ a lag-$m$ pair exists precisely when $\alpha,\beta$ are similar and $|\ell_i-k_i|\le m$ for all $i$. Moreover **every** such witness factors with the same composites in exactly $m$ steps by [convexity](CONVEXITY.md). Thus when the invertible parts are similar the two positive minima equal
$$
                    \lambda=d=\max\{1,\max_i|\ell_i-k_i|\}.
$$
For the ordinary graph metric use zero on identical matrices and this formula on distinct matrices in one component.

For necessity the stable parts are similar by the [stable-image argument](STABLE.md). The intertwiners carry each stable kernel into the other, since they commute with the indicated powers. The image of $N^m$ is therefore a quotient of a submodule of the space with operator $M$, taking the image under $g$ and then mapping by $h$. For a nilpotent operator $T$ on $W$ the number of blocks of length at least $j$ equals both
$$
             \dim(\ker T\cap T^{j-1}W)
               \quad\text{and}\quad \dim(T^{j-1}W/T^jW).
$$
The first expression cannot increase on restriction to an invariant subspace, and the second cannot increase on a quotient. On the image of $N^m$ the induced operator has block lengths $(\ell_i-m)_+$. Its tail counts are bounded by those for $M$, which for decreasing lists says $\ell_i-m\le k_i$ for every $i$. Reverse the roles to get the other inequality.

For sufficiency, on the stable parts choose an intertwining isomorphism $g$ and take $h=g^{-1}\alpha^m$, using right actions. For paired blocks of sizes $\ell,k$, take bases in which the operators lower the index by one, with all nonpositive indices denoting zero. Put $s=\max(0,\ell-k)$. Use
$$
                         e_i g=f_{i-s},\qquad f_j h=e_{j-(m-s)}.
$$
These formulas make sense since $s\ge\ell-k$ and $m-s\ge k-\ell$, including when one size is zero. They commute with the two lowering actions, and their composites lower by $m$. The direct sum gives the required pair. Setting $m=1$ recovers the one-step criterion. Taking $m$ large recovers the stable classification for shift and the transitive closure. The trace identification follows from the stable-image theorem.

## Permutations of the underlying set

The external relation $\sim_{bp}$ allows a conjugator that need not be linear. A test is to match the orbit counts of the invertible parts, including the number of infinite orbits, and also the following nilpotent data.

* Over a finite field match the full partitions.
* Over an infinite field match just the **sets of distinct positive block lengths**.

For the finite-field case see [*Counting distinct functional graphs from linear finite dynamical systems*, Proposition 2.9 and Theorem 2.10](https://arxiv.org/pdf/2105.09814#page=4).

To prove the test, each stable point $u$ has the same attached tree, namely that of $N$ at zero. Explicitly a nilpotent vector $z$ first killed after $j$ steps corresponds to $(u\alpha^{-j},z)$, with $j=0$ at the root. The [stable graph test](STABLE.md) now applies. For $F$ finite the sizes of the sets at depth at most $j$ are $|F|^{\dim\ker N^j}$, recovering the partition. Equal partitions suffice by similarity.

For $F$ infinite set $\theta=|F|$. For a nonzero nilpotent-space vector $x$ write $h(x)=\max\{r:x\in N^r W\}$, where $W$ is that space. This is the maximum depth of a descendant below $x$ in the attached tree. Write $K_r=\ker N\cap N^r W$. Root children of height $r$ are exactly $K_r\setminus K_{r+1}$. This is empty unless there is a block of length $r+1$, in which case it has size $\theta$. Thus the tree detects the stated set.

Conversely, a nonroot vertex of height zero has no children. At height $h>0$, for each $0\le r<h$, the solutions of $yN=x$ in $N^r W$ form a coset of $K_r$. At $r=h-1$ all these solutions have height $h-1$ and there are $\theta$ of them, since a block of length at least $h+1$ exists. For $r<h-1$, removing the nested coset for $r+1$ leaves $\theta$ solutions exactly when $K_r\ne K_{r+1}$, and none otherwise. The cardinal assertion follows by taking an affine line in a direction outside the smaller subspace. The set of lengths therefore determines every child multiplicity by height. Induction up the bounded tree gives sufficiency.

For clarity, the stable orbit counts also have algebraic descriptions.

* For $|F|=q<\infty$, the number fixed by $\alpha^j$ is $q^{\dim\ker(\alpha^j-1)}$. Subtract the numbers of points of proper divisor periods and divide the resulting exact-period count by $j$.
* For $F$ infinite let $P$ be the minimal polynomial of $\alpha$, using $1$ on the zero space. Each nonconstant monic divisor $p$ of $P$ occurs as a nonzero vector's annihilator polynomial, by taking a generator of the largest invariant-factor summand and multiplying by $P/p$. All annihilators divide $P$. Such a vector has period the least $j\ge1$ with $p\mid t^j-1$, or infinite orbit if there is no such $j$. Each occurring finite period from a nonzero vector gives $\theta$ orbits by scalar multiplication. Include also the fixed zero vector.
* If an infinite orbit occurs, it too occurs $\theta$ times. For uncountable $F$ this follows from the countability of each orbit. For countably infinite $F$, fix a vector $v$ on an infinite orbit. The powers taking $v$ to a scalar multiple of itself form a subgroup of $\mathbb Z$, so the corresponding nonzero scalars form a cyclic subgroup of $F^\times$. The orbits through scalar multiples of $v$ are indexed by the cosets of that subgroup. An infinite field has no multiplicative group with a cyclic subgroup of finite index. Otherwise its multiplicative group and hence each subgroup would be finitely generated abelian. In characteristic zero use the copy of $\mathbb Q^\times$ and its infinitely many primes. In positive characteristic use either the infinitely many irreducible polynomials in a transcendental element over the prime field, or the fact that an algebraic extension of a finite field has torsion multiplicative group. This proves the count in the last case too.
