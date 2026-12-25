# Three-homogeneous Latin trades of every binary rank

[Statement and sources](README.md) · [Lean theorem](../../lean/CavAnswer.lean) · [Finite checks](verify.py)

**Theorem.** For every $n\ge2$ there is a pair of disjoint mates $W,B$ such that each is a minimal 3-homogeneous Latin trade, each embeds in the addition table of $E_n=(\mathbb Z/2)^n$, and neither embeds in any $E_m$ with $m<n$. The two embeddings use separate labellings. This proves [the conjecture on p. 338](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0602/caven.pdf#page=2).

A trade is a nonempty partial Latin square having a disjoint mate in the same cells with the same sets of symbols in each row and each column. Minimality excludes every smaller nonempty trade contained in the trade, even one having a different mate. Three-homogeneity means that each active row, column and symbol is used exactly three times.

## Why the mate is forced

Suppose the row and column symbol sets at every occupied cell intersect in just the two entries shown there, one from each mate. In any subtrade of $W$ the two symbol sets can only shrink. A disjoint mate must therefore use the entry of $B$ at each retained cell. In particular, the cell where that symbol occurs in the same row of $W$ must be retained too. The same holds in the column.

In a row of size three the change between disjoint mates permutes three symbols without a fixed point, hence is a 3-cycle. The column change is also a 3-cycle. A subtrade meeting any row or column contains all its cells. Thus if the active rows are connected by shared columns, every nonempty subtrade is the whole trade. The argument is symmetric in $W,B$.

## A field parameter

Let $q=2^n$, $n\ge3$, $N=q-1$ and $F=\mathbb F_q$. We need an $a\in F$ for which $a(1+a)$ generates $F^\times$. This is the binary trace-zero case of [Cohen's prescribed-trace theorem](https://doi.org/10.1016/0012-365X(90)90215-4), since the image of $t\mapsto t^2+t$ is the trace-zero hyperplane. We give a self-contained argument that does not require a trace theorem.

Let $U$ be the image of this additive map and $f$ the quotient map from the additive group of $F$ to $F/U$. The kernel of $t\mapsto t^2+t$ is $\{0,1\}$, so $|U|=q/2$ and the quotient has order two. Suppose $U$ contains no generator. Then $f$ takes the same nonzero value on every generator.

If $p^2\mid N$ for a prime $p$, take a generator $z$. The elements $zy$, with $y$ running through the $p$th roots of unity, are all generators. Their exponents relative to $z$ have the form $1+jN/p$, coprime to $N$. Their sum is zero by the geometric sum formula, whereas the sum of their images under $f$ is nonzero since $p$ is odd. This is impossible.

Hence $N$ is squarefree. We claim that $f(t)=f(t^{-1})$ for every nonzero $t$. This holds for generators. Proceed by descending multiplicative order. For a nongenerator take a prime $p\mid N$ absent from the order of $t$. For each nonidentity $p$th root $y$, the order of $ty$ is $p$ times the order of $t$. Consequently $f(ty)=f((ty)^{-1})$ by induction. Both sums, over **all** $p$th roots, vanish, as the roots and their inverses each sum to zero. Comparing the two omitted terms gives the claim.

Choose $d\in U\setminus\{0,1\}$, possible because $|U|\ge4$. For $t\ne0,d$,
$$
\left(d^{-1}+(d+t)^{-1}\right)^{-1}=\frac{d(d+t)}t=d+\frac{d^2}t .
$$
Applying $f$, using its invariance under inversion and $f(d)=0$, gives $f(d^2/t)=f(t)=f(1/t)$. For $t=d$ this also holds directly. Thus $(d^2+1)/t$ lies in $U$ for every nonzero $t$. Since $d^2+1\ne0$, this gives every nonzero field element in $U$, a contradiction. The required $a$ exists.

## The two fillings

Put $b=1+a$. Neither $a$ nor $b$ is zero or one, and $a^2+a+1\ne0$ because $ab$ has order $N>1$. Thus none of $a,b,a/b$ has cube one. For the ratio use $a^2+ab+b^2=a^2+a+1$.

For each nonzero row $r$ use the following three columns and symbols.

| | First | Second | Third |
|---|---|---|---|
| Column | $ar$ | $r/b$ | $br/a$ |
| $W$ | $br$ | $ar/b$ | $r/a$ |
| $B$ | $ar/b$ | $r/a$ | $br$ |

Any equality of two columns would force $a^2+a+1=0$. The entries satisfy
$$
W(r,c)=r+c,\qquad B(r,c)=(r^{-1}+c^{-1})^{-1}.
$$
Thus $W$ lies in the addition table of $F$, and inverting all three sets of labels embeds $B$ in it as well. The additive group is isomorphic to $E_n$.

At a fixed nonzero column $c$ the three rows are $c/a,bc,ac/b$. Their white entries are $bc/a,ac,c/b$ and their black entries are $c/b,bc/a,ac$. The row and column conditions follow. Every nonzero symbol occurs once in each of the three positions of the row rule, hence three times.

The two displayed entries at a cell are common to its row and column symbol sets. The remaining row and column symbols, divided by $r$, are respectively
$$
(1/a,a^2),\qquad (b,1/b^2),\qquad (a/b,b^2/a^2).
$$
Equality in any pair would give one of the excluded cubes. The first cell of row $r$ shares its column with the second cell of row $abr$. Powers of $ab$ visit every nonzero row. This proves minimality by the forced-mate argument.

There are $2^n-1>2^{n-1}$ active rows, and as many columns and symbols. No injection of any one of these label classes into a smaller binary group is possible.

## Rank two

In $\mathbb F_4$ take $u^2+u+1=0$. Use every row and column, omitting just $c=ur$ in row $r$. Set $W=r+c$ and $B=ur+u^2c$. The first square uses the given labels and the second uses $ur,u^2c$ as row and column labels. The full Latin squares agree precisely on the omitted cells. Those entries form a transversal, so the restrictions are disjoint mates and are 3-homogeneous. At a used cell the missing row and column symbols $u^2r$ and $uc$ differ, so the intersection again has size two. Any two rows share an occupied column. The forced-mate argument applies, and four active rows exclude rank one.

## Relation to the cyclic construction

For $n\ge3$ put $h=(ab)^{-1}$ and index rows, columns and symbols respectively by $h^j,ah^j,bh^j$ for $j$ modulo $N$. Let $k$ satisfy $h^k=a/b^2$. Then the three column indices in row $j$ are $j,j+1,j+1-k$ and the white symbol indices are $j,j+k,j+1$. They are distinct, so $k$ is neither zero nor one. This is the $m_2=1$ case of [Cavenagh, Theorem 1](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0602/caven.pdf#page=4). The field labelling supplies the specified binary rank.

All three label classes have links that are single cycles. For symbols, too, the change matches three incidences without a fixed point, since the two squares are disjoint. The connected bitrade has $3s$ vertices, $9s$ edges and $6s$ faces when $s$ is the number of active rows. Gluing the triangles of opposite colours with opposite orientations gives genus one.

Since each active label class has more than half of $E_n$, every embedding in $E_n$ generates that group. This gives both constituents a minimal abelian representation in the [generation sense of Bonetta-Martin and McCourt](https://arxiv.org/pdf/1606.08122v1#page=4). The least order of a representing group is a different issue. For example, take $n=3$, $t^3=t+1$ in $\mathbb F_8$, and $a=t^2$. Then $b=t^6$, $h=t^{-1}$ and $k=3$. Over $\mathbb Z/7$ label symbol $j$ by $j$. Row and column labels $-2j,3j$ embed $W$, and $3j+3,-2j$ embed $B$, as direct substitution shows.
