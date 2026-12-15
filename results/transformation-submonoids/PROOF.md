# Partial inner automorphisms of transformation submonoids

[Question and verification](README.md) · [Lean theorem](../../lean/TransformQuotient.lean) · [Finite checks](verify.py)

Let $S$ be a submonoid of the transformations of a set $X$. We give a presentation for $\operatorname{Inn}(S)$ that uses two subsets, two transformations and an equality test on pairs of observations. In [Problem 7.2 of Araújo et al.](https://arxiv.org/pdf/2605.00041v1#page=24) take $S=\langle G,t\rangle$ for the given permutation group and extra transformation. The construction applies to every such group, including when $t$ is itself a permutation outside $G$.

We compose functions from right to left. If transformations act on the right as in [§5](https://arxiv.org/pdf/2605.00041v1#page=8), reversing multiplication and interchanging the two multipliers gives exactly the same partial maps. Products of partial maps below are written in application order.

## Presentation

A code $T=(A,R,g,h)$ consists of $A\subseteq X$, $R\subseteq X^2$ and $g,h\in S$. Define its feasible transformations by

$$
D_T=\{x\in S:\operatorname{im}(x)\subseteq A,\ R\subseteq\ker(x)\},
\qquad \ker(x)=\{(i,j):x(i)=x(j)\}.
$$

Start with the following code for each $g,h\in S$.

$$
A=\operatorname{Fix}(gh),\qquad R=\{(i,gh(i)):i\in X\}.
$$

The operation on codes, applying $T=(A,R,g,h)$ first and $U=(B,Q,k,l)$ second, is

$$
T*U=\big(A\cap h^{-1}(B),\ R\cup(g\times g)(Q),\ gk,\ lh\big).
$$

Here $(g\times g)(Q)$ consists of the pairs $(g(i),g(j))$ for $(i,j)\in Q$. Take the closure of the initial codes under this operation.

For each code compute the following data from its feasible transformations.

$$
I_T=\bigcup_{x\in D_T}\operatorname{im}(x),\qquad
E_T=\bigcap_{x\in D_T}\ker(x),\qquad
P_T(i,j)=\{(x(i),x(j)):x\in D_T\}.
$$

In the empty case the union is empty, the intersection is $X^2$, and every observation set is empty.

**Theorem.** Identify two codes $T,U$ precisely when

1. $I_T=I_U$ and $E_T=E_U$, and
2. for every $i\in X$ and $(a,b)\in P_T(g(i),k(i))$ we have $h(a)=l(b)$.

The resulting quotient is isomorphic to $\operatorname{Inn}(S)$. If $S$ contains all constant transformations, condition 2 can be replaced by the two separate tests

$$
h|_{I_T}=l|_{I_T},\qquad (g(i),k(i))\in E_T\quad(i\in X).
$$

For $n=|X|$ finite, two bit arrays and two arrays of point indices suffice for a code. With constant-time indexing a raw product takes $O(n^2)$ time by scanning $Q$ and marking its images. This estimate excludes determining which observations are realized. A finite procedure is to list $S$ by closure from $G$ and $t$, filter by the two input constraints for each code, and compute the displayed data. There is no polynomial bound asserted for that enumeration or for the size of the quotient.

## Why the product works

Read $T$ as the partial map $x\mapsto hxg$ on $D_T$. For the basic codes the two constraints say exactly $ghx=x=xgh$, so the map is [the generator $\phi_{g,h}$](https://arxiv.org/pdf/2605.00041v1#page=5).

We maintain the two equalities $ghx=x=xgh$ on every feasible input, even though the actual domain of a product may have additional restrictions. Put $y=hxg$. For each position $i$ the equalities give

$$
y(h(i))=h(x(i)),\qquad g(y(i))=x(g(i)).
$$

Consequently $\operatorname{im}(y)=h(\operatorname{im}(x))$. Also $y(i)=y(j)$ exactly when $x(g(i))=x(g(j))$. Thus $y\in D_U$ imposes exactly the extra restrictions in $T*U$. The intermediate $y$ belongs to $S$ automatically by closure. The new output is $lyk=(lh)x(gk)$. The two equalities persist because $x=gyh$ and $kly=y=ykl$ give

$$
(gk)(lh)x=gkl\,y h=x,\qquad x(gk)(lh)=g y\,klh=x.
$$

Here $hx=yh$ and $xg=gy$ were used. This proves the induction, refining the inclusion of [Proposition 3.6](https://arxiv.org/pdf/2605.00041v1#page=4) to a formula for the exact domain. Every code gives a product of the desired generators, and conversely. The initial pair $(1,1)$ gives the identity.

## The equality test

The constraints imply $I_T\subseteq A$ and $R\subseteq E_T$. Tightening both constraints to $I_T,E_T$ keeps exactly the same set of feasible transformations. Hence condition 1 says precisely that the two domains agree. Given this, the two outputs at position $i$ agree on all inputs if and only if condition 2 holds, because it uses pairs from the **same** input. Thus the relation being factored out is precisely equality of the represented partial maps. The product formula makes it a congruence and proves the claimed isomorphism.

Suppose now $S$ has all constants. For every $a\in I_T$ the constant map at $a$ is feasible. Evaluating both outputs there forces $h(a)=l(a)$. On $I_T$, the map $h$ has left inverse $g$ by the first maintained equality. Hence $h(x(g(i)))=l(x(k(i)))$ is now equivalent to $x(g(i))=x(k(i))$ for each feasible $x$. This proves the separate tests, including sufficiency. In particular they apply when $G$ is transitive and synchronizes $t$. A rank-one word gives a constant and the group moves its value to every point. This covers the [synchronizing groups of reference 7, §3](https://arxiv.org/pdf/1511.03184#page=25) for nonpermutations $t$.

The joint test is essential in general. Let $X$ be the four binary pairs, let $G$ be the translation group, and put $t(a,b)=(a,0)$. The flip $s(a,b)=(1-a,b)$ commutes with every generator of $S=\langle G,t\rangle$. The codes for $(1,1)$ and $(s,s)$ therefore both give the identity on $S$, although their output factors differ everywhere and $I_T=X$. Their input factors also differ modulo $E_T$, which is equality because the identity transformation is feasible. The joint test identifies them correctly.
