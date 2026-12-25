# Forcing an elementary abelian subgroup with a toroidal Latin bitrade

**Theorem.** For every $k\ge3$ set $m=2^{k-1}$. There is a separated connected Latin bitrade $(W,B)$ on a torus of size $5m+4$ with the following property for every abelian group $G$.

$$
 W\text{ embeds in }G
 \quad\Longleftrightarrow\quad
 G\text{ contains a subgroup isomorphic to }(\mathbb Z/2)^k.
$$

Consequently $(\mathbb Z/2)^k$ is, up to isomorphism, the unique minimal abelian representation group of $W$ and the unique abelian representation group of least order. This answers the one-square version of [Question 4 of Bonetta-Martin and McCourt](https://arxiv.org/pdf/1606.08122v1#page=20) at fixed positive genus. We first construct a spherical companion of size $5m$ with the same subgroup property. There is no conflict with the paper's Theorem 1.4, which concerns the canonical group of a spherical bitrade.

## The spherical pair

A triple specifies a row, column and symbol, in that order. Use subscripts from $\mathbb Z/m$ and take rows $\rho,\sigma,p_i$, columns $c_i,c'_i$ and symbols $s_i,s'_i$. For each $i$ include the following five cells in both squares.

| Row | Column | White symbol | Black symbol |
| --- | --- | --- | --- |
| $\rho$ | $c'_i$ | $s_i$ | $s'_i$ |
| $\rho$ | $c_i$ | $s'_i$ | $s_{i+1}$ |
| $p_i$ | $c_i$ | $s_i$ | $s'_i$ |
| $p_i$ | $c'_i$ | $s'_i$ | $s_i$ |
| $\sigma$ | $c_i$ | $s_{i+1}$ | $s_i$ |

At each row and column, send each white symbol to the black symbol in its cell. At a fixed symbol, send the white column to the black column in the same row. Directly from the table the cycles are as follows.

* At $\rho$ the steps are $s_i\mapsto s'_i\mapsto s_{i+1}$. At $\sigma$ the step is $s_{i+1}\mapsto s_i$. At $p_i$ interchange $s_i,s'_i$.
* At $c_i$ the cycle is $(s'_i,s_{i+1},s_i)$, and at $c'_i$ it is $(s_i,s'_i)$.
* At $s_i$ the cycle is $(c'_i,c_{i-1},c_i)$, and at $s'_i$ it is $(c_i,c'_i)$.

Each list has distinct entries and no fixed point. Thus the squares are partial Latin squares, disjoint, with the same pairs on all three projections. Every vertex has one cycle, proving separation. A sub-bitrade containing one incident face must include the whole cycle by uniqueness across edges. Every column and symbol occurs at $\rho$, and every row uses a column, so this propagates to every face. This proves connectedness. With $5m+2$ vertices, $15m$ edges and $10m$ faces the Euler characteristic is two.

## The torus modification

Use two pairs of indices, $\{0,2\}$ and $\{1,m-1\}$. They are disjoint, and the two members of either pair are nonconsecutive even when $m=4$. For each pair $\{i,j\}$ introduce a fresh row $t$. Make the following changes for both ordered choices $(i,j)$ and $(j,i)$.

1. In cell $(\rho,c_i)$ change only the black symbol from $s_{i+1}$ to $s_{j+1}$.
2. Add cell $(t,c_i)$ with white symbol $s_{j+1}$ and black symbol $s_{i+1}$.

In column $c_i$ the step $s'_i\mapsto s_{i+1}$ acquires the intermediate entry $s_{j+1}$. At symbol $s_{i+1}$ the step $c'_{i+1}\mapsto c_i$ acquires the intermediate entry $c_j$. The resulting cycles are $(s'_i,s_{j+1},s_{i+1},s_i)$ and $(c'_{i+1},c_j,c_i,c_{i+1})$, respectively. The insertions are new at those vertices because the paired indices are distinct and nonconsecutive. Each new row is a transposition. The permutation at $\rho$ still alternates unprimed and primed symbols. Its square on unprimed symbols formerly sent $i$ to $i+1$. Now its cycle in order is

$$
 (0,3,4,\ldots,m-1,2,1),
$$

where the increasing run consists just of $3$ for $m=4$. No other cycles change. This verifies the bitrade and separation conditions and the same propagation through $\rho$ proves connectedness. We added two vertices and four cells per square. As the Euler characteristic is the number of vertices minus the number of white faces, it is now zero. These orientable surfaces therefore have the two stated genera, by the [bitrade surface correspondence](https://arxiv.org/pdf/1606.08122v1#page=3).

## The forced subgroup

Use additive notation and the convention that the sum of the three labels on each white face is zero. Denote a vertex and its label by the same letter. The first four white cells of the spherical table are unchanged in the torus construction. Subtraction in column $c_i$ and then in column $c'_i$ gives

$$
 p_i-\rho=s'_i-s_i=s_i-s'_i .
$$

The $m$ differences are distinct nonzero elements killed by two. Together with zero they force at least $m+1$ elements in the elementary abelian subgroup they generate. Its order is a power of two, hence at least $2m=2^k$. This proves the necessary condition even in infinite abelian groups.

This lower-bound argument uses the same forcing principle as [Cavenagh and Wanless, Lemma 11](https://arxiv.org/pdf/0807.2707#page=16). Their construction inserts pieces at black faces and preserves the original two white rows. In a group of exponent two those two complete rows would require a translation inducing an $m$-cycle for $m>2$. Here the changed white faces make the sharp embedding possible.

## An embedding attaining the bound

Let $F$ be the field of order $m$. Choose a generator $u$ of $F^\times$ and set

$$
 (x_0,x_1,\ldots,x_{m-1})=(0,1,u,u^2,\ldots,u^{m-2}).
$$

In the additive group $F\times\mathbb F_2$ let $a=(0,1)$. Give $c_i$ the label $C_i=(x_i,\mathbf 1_{x_i=0})$. Put $D_i=C_{i-1}+a$. Use labels

$$
 \rho=0,\qquad \sigma=a,\qquad p_i=C_i+D_i,\qquad
 c'_i=s_i=D_i,\qquad s'_i=C_i.
$$

The $C_i$ take one representative in each coset of $\langle a\rangle$. The $D_i$ take the complementary representatives. The column and symbol labels are therefore separately bijective. The white equations in the first four cells follow from $p_i=C_i+D_i$, and in the last cell from $D_{i+1}=C_i+a$.

The two old rows $p_0,p_1$ have labels $(u^{-1},0),(1,0)$. Each remaining $p_i$ has label $((1+u)x_{i-1},1)$. Their first coordinates are distinct and range over all nonzero field elements except $1+u^{-1}$. This proves row injectivity since $u$ has order $m-1\ge3$.

For the torus, label each new row by $C_i+C_j+a$ for its pair. Both new white equations now hold. The two new row labels are $(u,0)$ and $(1+u^{-1},1)$. The first avoids the existing second-coordinate-zero labels because $u\notin\{0,1,u^{-1}\}$. The second fills precisely the missing nonzero first coordinate in the other layer. Thus the embedding works in both genera.

The additive group just used is $(\mathbb Z/2)^k$. Composing with an inclusion gives the sufficient condition. Every embedding into this group generates it, already by the column labels. Conversely any other abelian representation group contains such a subgroup, and the displayed embedding can be taken inside that subgroup. If the subgroup is proper, this embedding fails to generate the whole group. This proves uniqueness in the paper's sense of [minimality](https://arxiv.org/pdf/1606.08122v1#page=4), as well as uniqueness at the least order.

The assertion is for one constituent. Indeed, the black equations at $(\rho,c'_i),(p_i,c_i),(p_i,c'_i)$ force $c_i+s_i=\rho$ in exponent two, while $(\sigma,c_i)$ forces $c_i+s_i=\sigma$. Thus the other constituent of these particular pairs for $k\ge3$ cannot embed in an elementary abelian 2-group.

## The two smallest ranks

Here is a separate rank-two example. Index rows, columns and symbols by $\mathbb F_4$ and take $u^2+u+1=0$. Delete the transversal $c=ur$. In the remaining cells use $r+c$ and $ur+u^2c$ as white and black symbols. The two full Latin squares agree exactly on the deleted transversal. Each vertex has three incident faces of each colour and its permutation is a derangement on three letters, hence a single cycle. Any two rows share a column, so propagation gives connectedness. There are twelve vertices and twelve white faces, giving genus one.

In any abelian embedding write $R_r+C_c=S_{r+c}$, negating symbol labels and translating so $R_0=C_0=0$. For $r\ne0$ the cells $(r,0),(0,r),(r,r)$ remain. Thus $R_r=C_r=S_r$ and $2R_r=S_0$. Subtracting any one of these three distinct row labels from the other two gives two distinct nonzero involutions. They generate a copy of $(\mathbb Z/2)^2$. The given labels attain this bound and the same minimality argument applies.

At rank one, a nonempty bitrade embedded in the two-element group needs two vertices of each colour class, since no used vertex can have degree one in the white square. It has at most four white cells. Its Euler characteristic is therefore at least two, excluding positive genus.
