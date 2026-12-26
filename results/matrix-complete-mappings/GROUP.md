# Explicit complete mappings of the general linear groups

For every prime power $q$ and $k\ge1$, except $k=1$ with $q$ odd and $(k,q)=(2,2)$, the following deterministic algorithm gives a permutation $F$ of $G=\mathrm{GL}_k(q)$ such that $g\mapsto gF(g)$ is a permutation too. Given the field in standard coordinates, one value costs $O(k^4)$ field operations plus a fixed finite base case. The whole table takes polynomial time in $|G|$. No general existence result for groups or Rees semigroups is needed.

This supplies the group input to [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.1, p. 59](https://arxiv.org/pdf/2608.25092v1#page=59), with the exceptions in [Proposition 8.1, pp. 36–37](https://arxiv.org/pdf/2608.25092v1#page=36). The [rectangle construction](PROOF.md) covers proper rank factors in the two exceptional cases. Here matrices multiply in their ordinary order. We use their auxiliary **left** action on columns, even when the same matrices represent right actions on row vectors in the monoid. The output product is always $gF(g)$.

## 1. A point stabilizer lift with one recursive call

Suppose a finite group $L$ acts doubly transitively on $\Omega$, where $|\Omega|\ge3$. Write $o$ for the base point and $H=L_o$. We require a supplied complete mapping $f$ of $H$. The action can have a kernel.

Choose a permutation $\sigma$ fixing $o$ and moving every other point, for instance one cycle off $o$. Set $y_o=z_o=1$. For $i\ne o$ choose
$$
 y_i o=i,\quad y_i i=o,\qquad z_i o=\sigma(i),\quad z_i i=i.
$$
Both requests concern ordered pairs of distinct points. There is no requirement that $y_i$ be an involution in the group. On input $g$ compute
$$
 i=g o,\qquad r=g^{-1}\sigma(i),\qquad
 h=z_i^{-1}g y_r^{-1},\qquad F(g)=y_r^{-1}f(h).
$$
Indeed $h o=o$, since $y_r^{-1}o=r$, and $h r=i$, since $y_r^{-1}r=o$. These identities include $i=o$, when the construction restricts to $f$ on $H$.

For the proof, run over $(i,h)\in\Omega\times H$, set $r=h^{-1}i$, and form
$$
 A=z_i h y_r,\qquad B=y_r^{-1}f(h),\qquad C=z_i h f(h).
$$
Then $AB=C$. Each column lists $L$ exactly once.

* From $A$, recover $i=A o$, then $r=A^{-1}\sigma(i)$ and $h=z_i^{-1}A y_r^{-1}$.
* From $B$, recover $r=B o$, then $h=f^{-1}(y_r B)$ and $i=h r$.
* From $C$, recover $i=\sigma^{-1}(C o)$, then $h$ by inverting $u\mapsto u f(u)$ at $z_i^{-1}C$.

Thus $F(A)=B$ works. Each evaluation uses a constant number of group operations, point actions and representative constructions, and a single evaluation of $f$. Forward evaluation requires no inversion of the permutations $f$ or $u\mapsto u f(u)$.

To match Wilcox's Proposition 14 exactly, use $Y_i=y_i^{-1}$ for his two-sided transversal and $X_i=z_i y_i$. Then $X_i o=i$ and $X_iY_i=z_i$. His factorization $Y_i h=dY_r$ has $r=h^{-1}i$, since $(Y_i h)^{-1}o=r$, and $d\in H$. Consequently $X_i d=z_i h y_r=A$ and $Y_r f(h)=B$. At the double coset level the two cosets are $H,D=L\setminus H$, and $D^2=L$ since $|D|>|L|/2$. Degree two really would fail, as $C_2$ with trivial stabilizer shows.

## 2. The recursive state and its representatives

Fix the original $k,q$, put $T=\mathbb F_q^\times$, and solve successively for
$$
 L_{m,t}=T^t\times \mathrm{GL}_m(q),\qquad m+t=k,
$$
starting with $(m,t)=(k,0)$. Stop at $m=1$ or at $q=2,m=3$ as described below. For $q=2$ and $k\ge3$ the latter stop comes first.

Otherwise use the projective points of $\mathbb F_q^m$ with $o=\langle e_1\rangle$. Only the matrix component acts. Any two distinct lines have independent representatives, so mapping extended bases gives double transitivity. The degree is at least three. The following choices avoid enumerating the points or solving a matching problem.

Represent a nonbase point $i$ uniquely by $v=(a,w)^T$ with first nonzero entry of its tail $w$ equal to 1. Put $\sigma(i)=\langle v+e_1\rangle$. This is translation by 1 on the first coordinate for each fixed normalized tail, hence a permutation without fixed points there, including in characteristic two. Let $j\ge2$ be the first nonzero coordinate after the first. Take the basis $e_1,v$ followed by the standard vectors other than $e_1,e_j$, in order. In that basis choose

* $y_i$ swapping the first two vectors and fixing the rest,
* $z_i$ sending $e_1$ to $e_1+v$ and fixing all other basis vectors.

Use identity torus coordinates for these elements. They have precisely the four actions in §1.

The stabilizer consists of
$$
 h=\left(b,\begin{pmatrix}a&R\\0&D\end{pmatrix}\right)
   =s(\ell)u(v),\qquad
 \ell=((b,a),D)\in L_{m-1,t+1},\quad v=a^{-1}R,
$$
where $s$ is block diagonal with the indicated outer coordinates and $u(v)$ is upper unitriangular with first row $(1,v)$, identity lower block and trivial outer coordinates. Here $v$ is a row. The kernel $U$ of projection to $\ell$ is the additive group of these rows.

Let $P$ be the recursively computed complete mapping on $L_{m-1,t+1}$ and $Q$ a complete mapping of the additive rows. Use
$$
 f(h)=u(Q(v))s(P(\ell)),\qquad
 h f(h)=s(\ell)u(v+Q(v))s(P(\ell)).
$$
Projection determines $\ell$ in each output, respectively by $P(\ell)$ and $\ell P(\ell)$. Cancelling the known section factors then determines $v$ by $Q$ and $1+Q$. This proves both permutations. In particular no equivariance under the diagonal blocks is assumed. For a diagonal element $e$ with blocks $a_e,D_e$, the change of coordinates is $s(d)u(v)s(e)=s(de)u(a_e^{-1}vD_e)$. It permutes the row coordinate. If $P(\ell)=((b',a'),D')$, the returned stabilizer matrix has top row $(a',Q(v)D')$ and lower block $D'$, with outer coordinates $b'$.

Keeping **all** torus coordinates together is essential for odd $q$. A separate complete mapping on each copy of $T$ would be impossible then.

## 3. Elementary pieces

On an abelian group written additively use the blocks
$$
 A_2(x,y)=(y,x+y),\qquad A_3(x,y,z)=(z,x+z,y).
$$
The determinants of $A_2,I+A_2$ are $-1,1$, and those of $A_3,I+A_3$ are $1,1$. The inverses of these four matrices have integer entries and therefore work on powers of any abelian group. In any dimension at least two use pairs, preceded by one triple for odd dimension.

* For $Q$ when $q>2$, multiply the row by any fixed $c\notin\{0,-1\}$. Take $1$ for odd $q$ and the polynomial basis element $X$ in characteristic two of extension degree at least two. Both $c$ and $1+c$ are units. For $q=2$ at a recursive step $m\ge4$, apply the blocks to the $m-1$ entries.
* At $m=1$ identify $L_{1,k-1}=T^k$. Use the blocks with addition replaced by multiplication, explicitly $(y,xy)$ and $(z,xz,y)$. There is no generator search or conversion to exponents. For $k=1$ with $q$ even use the identity on the odd-order $T$, including the trivial $T$ for $q=2$.

## 4. The binary base case

For $q=2,m=3$ the torus has disappeared and $|L|=7\cdot6\cdot4=168$. Let $\Omega$ be its Sylow 7-subgroups under left conjugation. The number of these is 1 or 8 by Sylow's theorem. A subgroup $P$ of order 7 acts as a 7-cycle on the seven nonzero vectors because the action is faithful. Its centralizer has order 7 since a permutation commuting with this cycle is determined by the image of one point and all cycle powers commute. Thus $|N_L(P)|\le7\cdot6$ by conjugation into $\operatorname{Aut}(P)$. This excludes normality, so there are eight points and the stabilizer has order 21.

If $P$ fixed another point $S$, then $P\le N_L(S)$. But $S$ is the unique Sylow 7-subgroup of its normalizer, a contradiction. Hence the other seven points form one $P$-orbit, proving double transitivity. The stabilizer has the identity as a complete mapping since squaring in a group of order 21 has inverse $x\mapsto x^{11}$.

For deterministic representatives list the 168 invertible binary matrices in lexicographic order, generate the cyclic subgroups from nonidentity elements with seventh power 1, and sort their distinct sorted lists. Use the first point as $o$, cycle the remaining seven in order, and take the first matrices satisfying §1 for each pair. This is fixed-size work. Recursing instead to $\mathrm{GL}_2(2)$ would break the induction.

## 5. Obstructions and complexity

The exclusions are genuine. In the abelian $T$ of even order the product of all elements is $-1$ by pairing inverses. A complete mapping would force that product to equal its square. For $\mathrm{GL}_2(2)\cong S_3$ via the three nonzero vectors, taking signs gives the same contradiction because exactly three permutations are odd. With the optional convention $\mathrm{GL}_0(q)=1$ take the identity.

Each projective step uses boundedly many matrix products, inversions, and basis changes, costing $O(m^3)$ field operations by ordinary elimination, plus $O(k)$ coordinate work and **one** smaller call. The total is $O(k^4)$ per entry with the constant binary base. If $N=|\mathrm{GL}_k(q)|$, then
$$
 N=q^{k^2}\prod_{j=1}^k(1-q^{-j})\ge q^{k^2}/4.
$$
Indeed the first factor is at least $1/2$, and the remaining product is at least $1-\sum_{j\ge2}2^{-j}=1/2$. Enumerating every matrix and filtering by elimination thus costs at most $4N$ candidate tests. With standard polynomial-basis fields the table takes $O(N k^4\,\mathrm{poly}(\log q))$ bit operations up to the fixed base and output encoding. If given just $q$, trial division to recover $p$ and enumerating monic degree-$e$ polynomials over $\mathbb F_p$ for $q=p^e$, testing divisibility by monic polynomials through degree $\lfloor e/2\rfloor$, suffice for polynomial setup in $q\le N+1$. The field setup bound is separate from the per-entry bound.

## Sources and attribution

* Marshall Hall and L. J. Paige, [Complete mappings of finite groups](https://msp.org/pjm/1955/5-4/pjm-v5-n4-p07-s.pdf#page=2), Pacific J. Math. 5 (1955), 541–549, Theorem 1 and Corollaries 1–2, pp. 541–542. These give the classical transversal, factorization and normal-subgroup lifts. The formula in §2 proves the splitting case directly.
* Stewart Wilcox, [Reduction of the Hall–Paige conjecture to sporadic simple groups](https://doi.org/10.1016/j.jalgebra.2008.11.033), J. Algebra 321 (2009), 1407–1428, [arXiv:1010.1323v1, §3, Proposition 14 and Corollaries 15–16, printed pp. 4–6](https://arxiv.org/pdf/1010.1323v1#page=5). In the preprint proof of Proposition 14 the displayed definition of $C(i,j)$ after (2) should read $z_i c(j)$, as the product immediately above it shows. The independent three-column proof in §1 uses the product.
* Anthony B. Evans, [The admissibility of sporadic simple groups](https://doi.org/10.1016/j.jalgebra.2008.09.028), J. Algebra 321 (2009), 105–116, §3, Lemma 4, p. 108, gives the doubly transitive implication for finite simple groups. The remark immediately following the lemma discusses the extension to nonsimple groups at index greater than two. The degree condition and proof in §1 cover the nonfaithful actions here directly.
* F. Dalla Volta and N. Gavioli, [Complete mappings in some linear and projective groups](https://doi.org/10.1007/BF01207458), Arch. Math. 61 (1993), 111–118, and [On the admissibility of some linear and projective groups in odd characteristic](https://doi.org/10.1023/A:1004924402272), Geom. Dedicata 66 (1997), 245–254. The [target paper, p. 36](https://arxiv.org/pdf/2608.25092v1#page=36) credits the latter's Theorem 3 for the odd-characteristic general linear existence result. No priority claim for the algorithm is intended.
