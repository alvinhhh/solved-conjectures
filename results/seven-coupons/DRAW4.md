# Seven coupons, drawn triples, four draws

**Theorem.** Let each draw independently sample a triple from the same arbitrary probability law on the 35 triples of $[7]$. Then
$$
 \boxed{\alpha_{\max}(7,4,4)=L=\frac{5229\sqrt{249}-81297}{2048}
 =0.593373163678\ldots .}
$$
Put $r=(\sqrt{249}-3)/6$. All maximizers have the following form. Fix any triple $A$, assign it mass $r/(4+r)$, and assign each of the four triples inside its complement mass $1/(4+r)$. All other masses are zero.

This answers the $b=4,k=4$ instance of [Zderzhikov and Shabanov, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38). The proof below uses a finite exact certificate. The accompanying [draw4.py](draw4.py) verifies every finite inequality with rational arithmetic in $\mathbb Q(\sqrt{249})$. No numerical optimization assumption enters the proof.

## Value within the proposed support

Call a list of triples **compatible** if there exists a triple $A$ such that each list entry equals $A$ or is disjoint from $A$. A compatible list covers all seven coupons precisely when it contains $A$ and at least two distinct triples in the complement.

For an input law on this support, write $h=p(A)$. At $0<h<1$, condition on the number $m$ of draws inside the complement. For $m=2,3$ the probability of seeing at least two different triples there is $1-\sum_i q_i^m$, where $q_i$ are their four conditional weights. Both terms are uniquely maximized at uniform weights by strict convexity. Other values of $m$ give zero success. The endpoints $h=0,1$ give zero as well.

With uniform conditional weights and $s=4h/(1-h)$, the success probability is
$$
 f(s)=\frac{4s(4^3-4)+6s^2(4^2-4)}{(s+4)^4}
     =\frac{240s+72s^2}{(s+4)^4}.
$$
Its derivative is $48(20-3s-3s^2)/(s+4)^5$, so its unique maximum is $f(r)=L$.

## Conditional squares

Fix the first two triples $X,Y$ and put $j=|X\cap Y|$. In this order use the four cells
$$
 I=X\cap Y,\quad D=X\setminus Y,\quad E=Y\setminus X,\quad O=[7]\setminus(X\cup Y).
$$
The profile of a third triple $Z$ is the string of four sizes of its intersections with these cells. For a cell $C$, write
$$
 M_C=|C|\cdot|C\cap Z\cap W|-|C\cap Z|\cdot|C\cap W|.
$$
For nonempty $C$ this is the inner product of the two vectors
$\sqrt{|C|}(\mathbf{1}_{i\in Z}-|C\cap Z|/|C|)_{i\in C}$
and its counterpart for $W$. Empty cells give zero.

The following constants specify the certificate.
$$
\begin{aligned}
 c&=(r^2/4-1)/3,& d&=-r/4,&u&=-(r+1)/3,&v&=-(r-1)/3,\\
 P&=\tfrac12[(2-d)L+(3-d^2)L/2],& R&=(2-d)L-P,\\
 T&=6(L-1)-d^2L-4(uP+vR),\\
 H&=\tfrac12[6(L-1)-dcL-2(uP-vR)-u^2P-v^2R],\\
 U&=23/100,& V&=(2-c)L-U,\\
 G&=(3-c^2)L/2-U+V,& W_0&=r^2T/4+rH+U-L.
\end{aligned}
$$
Here $L,P,R,T,U,V,G,W_0$ and $TU-H^2$ are strictly positive. In particular the matrix with rows $(T,H),(H,U)$ is positive definite. The exact sign tests are included in the verifier. The script denotes $W_0$ by `W`.

Use the coefficients $a,b,e,g$ from the table for $j$ at the profile of $Z$, and primes for $W$. Define $K(X,Y;Z,W)$ by
$$
\begin{array}{c|l}
 j & K\\ \hline
 0 & Paa'+Rbb'\\
 1 & aa'+M_Dbb'+M_Oee'\\
 2 & Taa'+H(ab'+ba')+Ubb'+Vee'+W_0M_Igg'\\
 3 & Laa'+GM_Ibb'.
\end{array}
$$

**$j=0$**

| Profile | a | b |
|:---:|---:|---:|
| 0021 | u | v |
| 0030 | 1 | -1 |
| 0111 | -0.669 | 0 |
| 0120 | 1.156 | 0.135 |
| 0201 | u | -v |
| 0210 | 1.156 | -0.135 |
| 0300 | 1 | 1 |

**$j=1$**

| Profile | a | b | e |
|:---:|---:|---:|---:|
| 0012 | -1.771 | 0 | 0 |
| 0021 | -0.130 | 0 | -0.898 |
| 0102 | -0.692 | 0.619 | 0 |
| 0111 | 0.706 | -0.579 | -0.649 |
| 0120 | 0.308 | 0.993 | 0 |
| 0201 | 1.490 | 0 | -0.947 |
| 0210 | 1.367 | 0 | 0 |
| 1002 | -1.949 | 0 | 0 |
| 1011 | 0.177 | 0 | -1.782 |
| 1020 | 0.232 | 0 | 0 |
| 1101 | -0.129 | -0.438 | -1.066 |
| 1110 | 0.533 | -0.364 | 0 |
| 1200 | 1.638 | 0 | 0 |

**$j=2$**

| Profile | a | b | e | g |
|:---:|---:|---:|---:|---:|
| 0003 | 1 | 0 | 0 | 0 |
| 0012 | 0.016 | 0 | -0.691 | 0 |
| 0102 | 0.016 | 0 | 0.691 | 0 |
| 0111 | -0.907 | 0 | 0 | 0 |
| 1002 | 0.634 | 0 | 0 | -0.922 |
| 1011 | -0.212 | 0 | -0.566 | -1.789 |
| 1101 | -0.212 | 0 | 0.566 | 0.375 |
| 1110 | -r/2 | -1 | 0 | 1 |
| 2001 | 0.019 | 0 | 0 | 0 |
| 2010 | 0 | 1 | -1 | 0 |
| 2100 | 0 | 1 | 1 | 0 |

**$j=3$**

| Profile | a | b |
|:---:|---:|---:|
| 0003 | d | 0 |
| 1002 | -0.340 | 0.538 |
| 2001 | c | 1 |
| 3000 | 1 | 0 |


All decimals in the coefficient tables are exact. Each term containing $M_C$ is a scaled inner product with the coefficient multiplying the vector at each argument. The scalar block for $j=2$ is an inner product using the positive definite matrix above. Thus, at any fixed $X,Y$, independence and identical distribution of the remaining draws give
$$
 \mathbb E[K(X,Y;Z,W)\mid X,Y]\ge 0
$$
by replacing each inner product by the squared norm of the mean.

## Finite inequality

For $q=(X,Y,Z,W)$, let $\overline K(q)$ be the average of $K$ over all 24 permutations of the positions, counting multiplicities. The certificate has the stronger pointwise property
$$
 \Delta(q)=L-\mathbf{1}_{\cup q=[7]}-\overline K(q)
 \begin{cases}
 =0&\text{if compatible},\\
 >1/200&\text{otherwise}.
 \end{cases}
$$
Here are the counts of cases up to relabeling coupons, retaining draw order.

| $j$ | zero | above $1/200$ |
|---:|---:|---:|
| 0 | 16 | 74 |
| 1 | 0 | 257 |
| 2 | 17 | 178 |
| 3 | 11 | 24 |
| Total | 44 | 533 |

For reproducibility, the following loop specifies the full finite check. It uses seven binary rows, one for each coupon, recording which draws contain it. Start with seven empty rows. At each of four steps, for each distinct current row $t$ of multiplicity $n_t$, choose $0\le m_t\le n_t$, with $\sum_t m_t=3$. Replace the copies of $t$ by $n_t-m_t$ copies of $t0$ and $m_t$ copies of $t1$. Iterate over all such choices. This gives precisely one sorted representative per ordered pattern, since deletion of the last column recovers the previous sorted rows and all extension multiplicities can be read off. At each leaf:

1. Read the four columns as sets and compute $\Delta$ by substitution into the table.
2. Test all 35 choices of $A$ for compatibility. In the compatible case check $\Delta=0$. Otherwise check $\Delta-1/200>0$.
3. For exact signs write every number as $a+b\sqrt{249}$ with rational coefficients. If the terms have opposite signs compare $a^2$ and $249b^2$. Equality of nonzero opposing terms is impossible.

[draw4.py](draw4.py) implements this enumeration and all sign tests using the Python standard library. Run with Python 3.10 or later. The 577 patterns reduce to 62 up to reordering the draws, of which 10 have zero remainder. This further reduction is used only as a cross-check.

For example, with distinct disjoint triples $X,Y$, the lists $X,X,X,Y$ and $X,X,Y,Y$ yield respectively $(dL+P+R)/2=L$ and $(d^2L+2P-2R)/3=L$ for $\overline K$. Those equations determine $P,R$. The other weights likewise enforce zero remainder on compatible outcomes, leaving $U$ free to make the scalar block positive definite.

## Global bound and equality

Taking expectations gives the quantitative inequality
$$
 L-\Pr(\text{cover in four draws})
 \ \ge\ \frac1{200}\Pr(\text{four draws are incompatible}).
$$
Indeed every permuted kernel has nonnegative expectation. The proposed law attains $L$ by the calculation above.

At equality every ordered quadruple of support triples, including repetitions, must be compatible. In particular two support triples cannot meet in exactly one point. Since $L>0$, a covering support quadruple exists. It is compatible, so it contains disjoint support triples $S,T$. Write $z$ for the one remaining coupon. Any other support triple must consist of $z$ and two points of $S$, or of $z$ and two points of $T$, since intersections of size one are forbidden. Both kinds cannot occur because they would meet just at $z$. The whole support therefore fits a single proposed partition, and the strict optimization on that support establishes exactly the stated equality cases.

This proof covers only the four-draw objective for drawn triples. It makes no claim about $5\le k<100$, a common comparison law for different horizons, the expected collection time, or priority.
