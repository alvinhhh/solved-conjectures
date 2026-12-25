# How small can a C-loop with a given associator be?

[Question and scope](README.md) · [Formal counterexample](../../lean/CLoopSize.lean) · [Finite checks](verify.py)

Write KPV for [Kinyon, Phillips and Vojtěchovský, *C-loops, extensions and constructions*](https://arxiv.org/pdf/math/0412390). A C-loop satisfies
$$
 x(y(yz))=((xy)y)z.
$$
We use their associator $[x,y,z]=((xy)z)^{-1}(x(yz))$. A loop is flexible if $(xy)x=x(yx)$ for all $x,y$.

**Theorem.** For $n>1$ the least size of a C-loop having an associator of order $n$ is $4n$ for odd $n$ and $5n$ for even $n$. If one requires nonflexibility, only $n=2,4$ change, both to $8n$.

This refutes [Conjecture 5.13](https://arxiv.org/pdf/math/0412390#page=13) even with the stronger requirements of nonflexibility and $n>2$. At $n=6$ the example has 30 elements instead of the proposed minimum of 48.

## The even construction

Use the ten-element Steiner loop $Q$ from KPV Example 4.4, relabelled as follows. Adjoin an identity $0$ to the nine points of the affine plane over $\mathbb F_3$, numbering $(a,b)$ by $1+3a+b$ for $a,b\in\{0,1,2\}$. Thus point 1 is the vector zero. The product $i*j$ of distinct points is the third point on their line, the negative of their vector sum. Set $i*i=0$. This commutative operation has $i*(i*j)=j$.

Fix $p=4$. The four lines through $p$ are $\{p,v,w\}$ with the ordered pairs

$$
 (v,w)=(1,7),\ (9,2),\ (6,5),\ (3,8).
$$

Define an integer table $f$ by the following rule on each such line, with all entries outside the four squares zero.

$$
\begin{array}{c|rrr}
 f&p&v&w\\ \hline
 p&1&1&0\\
 v&0&0&0\\
 w&1&-1&0
\end{array}
$$

This specializes KPV Proposition 4.1, equation (9), with $(a,b,c,d)=(1,0,0,0)$ on these lines and the zero block elsewhere. The squares overlap only at $(p,p)$. The choice of orientations makes the order calculation short. In particular, for all $i,j\in Q$,

$$
 f(i,j)+f(i,i*j)=f(i,i)=f(j,i)+f(j*i,i).
$$

For a distinct nonidentity pair the equalities are row and column sums on its line. Equality or an identity argument follows from the zero border.

For $m\ge1$ use the central extension from KPV on $\mathbb Z/m\times Q$,

$$
 (a,i)(b,j)=(a+b+f(i,j),i*j).
$$

The unit is $(0,0)$. Both divisions have unique solutions since the second coordinate determines the missing point and then the first coordinate determines the missing residue. The inverse of $(a,i)$ is $(-a-f(i,i),i)$. Left or right multiplication twice by $(b,j)$ adds $2b+f(j,j)$ to the first coordinate and fixes the second, by the two sums. This translation commutes with left and right multiplication by any element, giving the C-identity.

Now take $x=(0,1), y=(0,4), z=(0,2)$. Their intermediate products are $xy=(0,7)$ and $yz=(0,9)$. Hence

$$
 (xy)z=(0,6),\qquad x(yz)=(0,5),\qquad [x,y,z]=(0,4).
$$

On the two layers indexed by $0,4$ the identification $(a,0)\mapsto 2a,\ (a,4)\mapsto 2a+1$ is an isomorphism to addition modulo $2m$. The single carry occurs at $(4,4)$. The associator therefore has exact order $n=2m$, while the loop has size $10m=5n$. For $m>2$ the two values $(yx)y=(2,1)$ and $y(xy)=(0,1)$ show nonflexibility.

## The lower bound

Let $t$ be an associator of order $n>1$ in a finite C-loop $L$, and $N$ its nucleus. We use [Phillips and Vojtěchovský, *C-loops, an introduction*, Corollary 2.4, Proposition 2.8, Lemma 2.9 and Proposition 3.1](https://arxiv.org/pdf/math/0701711#page=4). The nucleus is a normal subgroup, squares lie in it, and $Q=L/N$ is a Steiner loop. The index cannot be two, and $L$ is nonassociative. In particular $|Q|\ge4$. The only possible orders of $Q$ below ten are four and eight, both associative. Equivalently, the nonidentity points of a nontrivial Steiner loop give a Steiner triple system, and the systems on three and seven points give the Klein group and the elementary abelian group of order eight.

If $t\notin N$, its image is a nonidentity associator in $Q$. Hence $|Q|\ge10$ and $n$ is even. The square $t^2\in N$ has order $n/2$, so $|L|\ge5n$.

If $t\in N$, then $n$ divides $|N|$. Thus $|L|\ge4n$. More precisely, for even $n$ this case forces $|L|\ge8n$. Otherwise the only possibility is $|Q|=4$ and $N=\langle t\rangle$ cyclic of order $n$. By [KPV Theorem 2.4](https://arxiv.org/pdf/math/0412390#page=4), this is a nuclear extension with multiplication

$$
 (a,i)(b,j)=(a+\theta_i(b)+f(i,j),i+j)
$$

over the Klein group, where each $\theta_i$ is an automorphism of $N$. Every such automorphism preserves $2N$ and acts trivially on $N/2N$. Reducing the first coordinate modulo $2N$ therefore gives a surjective homomorphism onto a C-loop of order eight. It is a loop by the same coordinatewise division argument, and inherits the identity.

Every C-loop of order eight is associative by the cited Proposition 3.1. One can also see this directly here. In the binary reduction of [KPV equation (9)](https://arxiv.org/pdf/math/0412390#page=7) the row indexed by the sum of the two basis vectors is the sum of their rows, and likewise for columns. Thus the reduced factor is bilinear and satisfies the associative cocycle identity. Either way every associator maps to the identity, whereas the generator $t$ of the even cyclic nucleus survives reduction. This contradiction proves the bound.

## Remaining cases and sharpness

[KPV Proposition 5.11 and Corollary 5.12](https://arxiv.org/pdf/math/0412390#page=12) supply nonflexible loops of size $4n$ for all odd $n>1$. This completes the unrestricted minimum.

Suppose now that nonflexibility is required and $n=2$ or $4$. In the outside case $|L|<8n$ would force $|N|=n/2$, since $n/2$ divides $|N|$ and $|Q|\ge10$. Trivial nucleus makes the loop Steiner, hence flexible, and nucleus of order two implies flexibility by KPV Corollary 5.3. The inside case already costs $8n$. For existence use the construction just before KPV Corollary 5.12 with cyclic kernel of order $2n$. Proposition 5.11 gives nonflexibility, while their displayed associator is twice a generator up to sign, of order $n$. This also works for $n=2$ since the kernel then has order four.
