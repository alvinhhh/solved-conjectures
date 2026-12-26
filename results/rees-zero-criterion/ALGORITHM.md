# Deciding complete mappings from a Cayley table

**Theorem.** Given the full multiplication table of a nonempty finite semigroup, it is decidable in deterministic polynomial time whether there is a permutation $f$ for which $x\mapsto xf(x)$ is a permutation. This also gives a polynomial algorithm under each promise in [Problem 15.10, pp. 60–61](https://arxiv.org/pdf/2608.25092v1#page=60) of Araújo, Bentz, Cameron, Hendrey and Kinyon, namely regular, inverse, completely regular, completely zero-simple or aperiodic.

The algorithm uses the [cycle criterion](PROOF.md) and the principal-factor reduction of [Theorems 4.1 and 4.4](https://arxiv.org/pdf/2608.25092v1#page=11). The input contains no decomposition, group generators or labels. The conclusion is a decision bound. In particular, it does not require an efficient algorithm for constructing a complete mapping of every group satisfying Hall–Paige.

## Principal factors

Let $S$ have $N$ elements. Compute $xS^1$, $S^1x$ and $S^1xS^1$ by enumeration, allowing the formal identity on either side. Equality of the respective sets defines Green's $\mathcal R,\mathcal L,\mathcal J$ relations. For each $\mathcal J$-class $J$, use the table on $T=J\cup\{\bot\}$ with a fresh absorbing zero $\bot$ and all products leaving $J$ set equal to $\bot$. Use this convention even for the minimal class.

To see why testing the factors suffices, suppose $f$ and $t(x)=xf(x)$ are permutations. The two-sided ideal of $t(x)$ is contained in that of $x$. Following the cycles of $t$ forces equality. Applying the same argument to $t\circ f^{-1}$ gives equality with the ideal of $f(x)$. Thus the two permutations preserve every class and give complete mappings on the factors after fixing $\bot$. Conversely a complete mapping on a factor fixes $\bot$, since the product map already sends $\bot$ to itself. All selected products in $J$ therefore stay in $J$. The restrictions glue to a complete mapping on $S$.

If no $x\in J$ has $x^2=x$, the factor is null by Theorem 4.1 and cannot pass. Otherwise choose such an idempotent $e$. The factor is completely zero-simple. In particular, an original zero of $S$ lies in its own idempotent class and passes this step just like any other idempotent singleton.

## Extracting the matrix

The $\mathcal R,\mathcal L$ relations computed in $S$ restrict to those on the nonzero elements of $T$. For example, if $x=ys$ and $x,y\in J$, choose $y'$ with $yy'y=y$ by regularity. Then $y(y'x)=x$. The ideal of $y'x$ is both contained in and contains that of $x$, so $y'x\in J$. This realizes the same right multiple inside $T$. The reverse implication follows immediately from the definition of $T$, and the left argument is dual.

Index these right classes by $I$, the left classes by $\Lambda$. Use the group $G=R_e\cap L_e$ with identity $e$. Pick
$$
 a_i\in R_i\cap L_e,\qquad b_\lambda\in R_e\cap L_\lambda
$$
using $e$ itself at the two base indices. Compute $p_{\lambda j}=b_\lambda a_j$ in $T$. These products belong to $G$ or equal $\bot$. The coordinates are
$$
 (i,g,\lambda)\longmapsto a_i g b_\lambda .
$$
Indeed, in any Rees representation guaranteed by Theorem 4.1 the first and last indices distinguish the right and left classes because every row and column has support. The entry at the indices of $e$ is nonzero since $e^2=e$. Consequently the coordinate map on each fiber multiplies the middle coordinate by fixed group elements on the two sides and is bijective onto $R_i\cap L_\lambda$. The position of $b_\lambda a_j$ gives the claimed range, and associativity gives the required multiplication rule. Only the existence of such a representation was used. Finding its coordinates takes table lookups and set operations.

## Testing the group and support

Let $m=|I|$, $n=|\Lambda|$. Seek a supported integral array with row sums $m$ and column sums $n$ by the flow in the [criterion](PROOF.md#testing-the-criterion). Reject this factor if no flow exists. With a flow, accept the factor if $mn$ is even.

Let $q$ be the largest power of two dividing $|G|$. If $q=1$ accept. Otherwise compute the order of each element by at most $|G|$ multiplications. A Sylow 2-subgroup is cyclic exactly when an element $g$ of order $q$ occurs. If none does, accept by Hall–Paige and the criterion. If one does, [Lemma 5.3](https://arxiv.org/pdf/2608.25092v1) supplies a normal odd complement $K$. It consists precisely of the elements of odd order, since an odd-order element maps trivially to the 2-group quotient. Assign residue $a$ modulo $q$ to the elements of $g^aK$. These cosets exhaust $G$, are disjoint for $0\le a<q$, and give a surjective homomorphism to $C_q$.

Apply the directed cycle test to this projection and the computed array. Accept the factor exactly when some strong component has inconsistent potential differences. Accept $S$ exactly when all factors pass.

## Cost and implementation

All sets above have polynomial size and are obtained by enumerating elements and products. The Rees coordinates number $mn|G|=|J|$. Even one-unit flow augmentation takes at most $mn\le |J|$ successful paths. Each search is linear in the size of the flow graph. Strong components and the subsequent potential tests are linear in the size of the labelled graph. All capacities, orders and residues have $O(\log(N+1))$ bits. There are at most $N$ factors. Validating associativity also takes polynomial time, so the same bound holds if invalid tables are rejected.

[decide.py](decide.py) implements this procedure using the Python standard library. Its command-line input is a JSON square array of integers in $0,\ldots,N-1$. Entry $(x,y)$ is $xy$. For instance,

```sh
printf '%s\n' '[[0,1],[1,0]]' | python3 -B decide.py
printf '%s\n' '[[0,1,2],[1,2,0],[2,0,1]]' | python3 -B decide.py
python3 -B verify.py
```

The first two outputs are `NO` and `YES`. The [test program](verify.py) compares the procedure with direct transversal search on all 122 labelled semigroups of orders one through three and 90 further examples. It also checks 13 constructed instances against their expected decisions and six invalid inputs. These finite checks are independent of the proof of the decision bound.
