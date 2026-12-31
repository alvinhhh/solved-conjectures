# Ordinal ranks for locally finite operators

Here is an explicit form of the [embedding criterion](MODULES.md) on countable-dimensional spaces, including spaces over uncountable fields. Locally finite means that each vector lies in a finite-dimensional invariant subspace, equivalently that the $F[t]$-module is torsion. No common annihilating polynomial is required.

The analogous theorem for countable abelian $p$-groups is classical. See [Calderoni and Thomas, Appendix A, Theorem A.1 and Corollary A.2](https://sites.math.rutgers.edu/~sthomas/TFA.pdf#page=21), crediting [Barwise and Eklof, Corollary 5.4](https://doi.org/10.1016/0003-4843(70)90006-9). For the finer **isomorphism** criterion over arbitrary fields see the Mackey–Kaplansky theorem in [de Seguins Pazzis, Theorem 1.1](https://arxiv.org/abs/2208.04915). We include the embedding argument with a countable generating family so that no countability of the underlying set is needed.

## Criterion

Let $R$ be a principal ideal domain, $p$ a prime element and $k=R/(p)$. For a $p$-primary torsion module $M$, set
$$
 M^0=M,\qquad M^{\alpha+1}=pM^\alpha,\qquad
 M^\delta=\bigcap_{\alpha<\delta}M^\alpha\quad(\delta\text{ a limit ordinal}).
$$
Use $B[p]=\{x\in B:px=0\}$ and $r_\alpha(M)=\dim_k M^\alpha[p]$.

**Theorem.** If $M$ is countably generated and $N$ is any $p$-primary torsion module, then
$$
   M\hookrightarrow N\quad\Longleftrightarrow\quad
   r_\alpha(M)\le r_\alpha(N)\quad\text{for every ordinal }\alpha .
$$
Necessity holds because homomorphisms preserve the filtrations, by transfinite induction.

Apply the theorem for each monic irreducible $p$ to the primary components of the two **image modules**. Torsion modules split into these components by Bézout's identity on each element and maps preserve the components. When both images have at most countable dimension over $F$, c-conjugacy is equivalent to equality of all the labelled ranks. It suffices to use countable ordinals in that case. Indeed each primary module is an increasing countable union of finite-length submodules, and each strict successor drop is detected on one of them. Each such submodule detects only finitely many drops, and every successor step before stabilization is strict.

## Finite socles

Multiplication by any element coprime to $p$ acts bijectively on every submodule, by Bézout's identity modulo the power killing a given element. The transfinite filtration must eventually stabilize since every strict drop removes elements permanently. The stable term is $p$-divisible and hence divisible.

We recall why any divisible module over a PID is injective. When extending a homomorphism $f$ from a submodule $B$ across $x$, choose a generator $a$ for the ideal of scalars $r$ with $rx\in B$. Assign $x$ a value $y$ with $ay=f(ax)$, taking any value if $a=0$. This respects all relations. A maximal extension by Zorn's lemma is therefore defined everywhere. In particular a divisible submodule splits off.

Write $E=R[1/p]/R$. This divisible module has $E[p]\cong k$, and its proper submodules are $E[p^n]$ for $n\ge0$. Indeed any element of exact exponent $n$ generates $E[p^n]$ and unbounded exponents generate all of $E$. In particular $E$ is artinian.

If $r_0(B)=r$ is finite, embed $B[p]$ into $E^r[p]$ and extend to $B\to E^r$ by injectivity. This map is injective since every nonzero primary submodule meets the socle. Hence $B$ is artinian. Its finite-power chain stabilizes after a finite number of steps, and the resulting divisible submodule splits off. A complement is killed by some $p^n$ and embeds into $E^r[p^n]$, so has finite length. The divisible part is a finite direct sum of copies of $E$. To see this, extend a basis of its socle to coherent chains of successive $p$-roots. These define a map from the corresponding sum of copies of $E$, injective on socles and thus injective. Its image splits off and leaves a complement with zero socle, hence zero. We conclude
$$
                B\cong E^d\oplus\bigoplus_{i=1}^s R/(p^{n_i}),\qquad d+s=r .
$$

For two modules with finite socles the finite-index inequalities $r_j(M)\le r_j(N)$, $j=0,1,\ldots$, suffice. These count summands of lengths greater than $j$, with $E$ given infinite length. Match the finite lists of lengths in decreasing order. Each source length has a target at least as large, so the corresponding summands embed, including finite cyclics in $E$.

## Starting at the first finite tail

Assume all the stated inequalities. If every $r_\alpha(N)$ is infinite, the stable divisible term of $N$ has room for the socle of $M$, which has at most countable dimension by the finite-length exhaustion. Extend this socle embedding to $M$ by injectivity. The same kernel argument proves the theorem in this case.

Otherwise let $\gamma$ be the least index with $r_\gamma(N)$ finite. The finite-socle argument at $\gamma,\gamma+1,\ldots$ embeds $M^\gamma$ into $N^\gamma$. This initial map satisfies the following condition on its domain $S=M^\gamma$:
$$
                     f(S\cap M^\beta)\subseteq N^\beta
                        \quad\text{for every }\beta .                   \tag{1}
$$
For $\beta\le\gamma$ this is immediate. Above $\gamma$ use $(M^\gamma)^\eta=M^{\gamma+\eta}$, and likewise for $N$, by transfinite induction.

## Extending one simple quotient

Suppose $S\supseteq M^\gamma$, $S/M^\gamma$ has finite length, and $f:S\to N$ is injective and satisfies (1). Take $x_0\notin S$ with $px_0\in S$. The coset $x_0+S$ contains an $x$ such that
$$
               x\in M^\alpha,\qquad (x_0+S)\cap M^{\alpha+1}=\varnothing
                      \quad\text{for some }\alpha<\gamma .
$$
Indeed the intersections with $M^\beta$ for $\beta\le\gamma$ start nonempty and end empty. Modulo $M^\gamma$ the nonempty intersections are nested cosets whose direction submodules lie in $S/M^\gamma$. They can strictly shrink only finitely often by finite length. Each intersection is a union of full cosets of $M^\gamma$, so emptiness cannot first occur at a limit stage.

By (1), $f(px)\in N^{\alpha+1}$. The solutions to $py=f(px)$ in $N^\alpha$ form a coset of $N^\alpha[p]$, of infinite dimension. But $S[p]$ is finite-dimensional since $M^\gamma[p]$ is and $S/M^\gamma$ has finite length. Thus some solution $y$ lies outside $f(S)$, since otherwise all differences would be in $f(S)[p]$.

Map $s+rx$ to $f(s)+ry$. This is well-defined since the annihilator of $x+S$ is $(p)$, and injective since $y\notin f(S)$ and the added quotient is simple. To check (1), suppose $s+rx\in M^\beta$. If $p\mid r$ use the old map on $S$. Otherwise multiplication by $r$ is invertible on every submodule. The maximal choice of $\alpha$ forces $\beta\le\alpha$, by applying its inverse to $s+rx$. Consequently $rx\in M^\beta$, so $s\in S\cap M^\beta$, and both $f(s),ry$ lie in $N^\beta$.

Enumerate the generators of $M$. For each generator $z$ killed by $p^n$, adjoin $p^{n-1}z,\ldots,pz,z$ in that order, skipping terms already present. Each step adds just a simple quotient and every finite stage retains finite length modulo $M^\gamma$. The union is the required embedding.

The limit conditions matter. Take $B=\bigoplus_{n\ge1}R/(p^n)$. The modules $B$ and $B\oplus E$ have equal socle ranks at every finite step, yet at $\omega$ their ranks are zero and one. For $R=F[t]$ and $p=t-1$ they can themselves serve as image modules, since multiplication by $t$ is invertible on each. This gives two countable-dimensional linear automorphisms that the finite tests alone fail to distinguish.
