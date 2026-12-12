# A minimum separation of two residuated-lattice identities

[Question, earlier work and verification](README.md) · [Lean statement](../../lean/ResiduatedAnswer.lean)

## The question

Let $L$ be a bounded lattice with a commutative associative multiplication, unit the greatest element $1$, and a residual satisfying
$$
ax\le y\quad\Longleftrightarrow\quad a\le x\to y .
$$
Put $r=x\to y$ and $s=y\to x$. We use the following two laws, each quantified over all $x,y$.
$$
\begin{aligned}
rs &= r\wedge s, \qquad\text{(P)}\\
x\wedge y &= x(s\to r)\vee y(r\to s). \qquad\text{(C)}
\end{aligned}
$$
Condition (C) is [Definition 3 on p. 215](https://www.anstuocmath.ro/mathematics/anale2019vol1/10_Piciu%20D.%2C%20Dan%20C.%2C%20Chirtes%20F.pdf#page=5). Piciu, Dan and Chirteș prove that (C) implies (P) and [ask for an example disproving the converse](https://www.anstuocmath.ro/mathematics/anale2019vol1/10_Piciu%20D.%2C%20Dan%20C.%2C%20Chirtes%20F.pdf#page=7).

**Theorem.** A counterexample exists. The minimum size is six, and at that size there is precisely one isomorphism type.

## The witness and a family

Use the six-element lattice
$$
0<a,b<c<d<1,\qquad a\parallel b.
$$
Take $1$ as unit, set $d^2=d$, and set every other product of two proper elements equal to $0$. This lattice with its multiplication occurs in the [2017 catalogue of Galatos and Jipsen, p. 18](https://math.chapman.edu/~jipsen/preprints/RLlist3.pdf#page=18). The element $d$ makes the product of the two residuals at the incomparable pair equal to their meet. Their equality also forces the right side of (C) to be the join of the original pair.

Here is a direct verification that works more generally. Replace the four elements $0,a,b,c$ with any bounded lattice $M$ of bottom $0$ and top $c$. Add two new elements $d,1$ above all of $M$, with $d<1$. Keep the same multiplication rule. This is a special case of [Galatos and Ugolini, Lemma 2.6](https://doi.org/10.1007/s11083-023-09626-w). No finiteness or distributivity is required.

For a triple below $1$, both ways to associate give $d$ if all entries are $d$ and $0$ otherwise. Triples involving $1$ reduce by the unit rule, and the table is symmetric. For the residual take
$$
x\to y =
\begin{cases}
y & x=1,\\
1 & x\ne 1,\ x\le y,\\
c & x=d,\ x\not\le y,\\
d & x\in M,\ x\not\le y.
\end{cases}
$$
In each case the multipliers $t$ satisfying $tx\le y$ are exactly the elements below or equal to the displayed value. The first two cases follow from the unit rule and $tx\le x$. In the third, precisely the old elements work. In the last, every element except $1$ works.

If $x\le y$ then $r=1$, so (P) holds. Also $s\to 1=1$ and $1\to s=s$. Hence the right side of (C) is $x\vee ys=x$ by adjunction. The case $y\le x$ follows by symmetry.

If $x,y$ are incomparable then both belong to $M$ and $r=s=d$. Thus $rs=d^2=d=r\wedge s$. But $d\to d=1$, so (C) would assert $x\wedge y=x\vee y$. **The combined law holds at a pair exactly when its members are comparable.** Taking the four-element diamond for $M$ gives the promised failure at $a,b$, where the two sides are $0$ and $c$.

## Minimum size and uniqueness

Assume (P) and choose a pair failing (C). Write
$$
m=x\wedge y,\qquad j=x\vee y,\qquad d=r\vee s.
$$
By adjunction multiplication preserves joins in each variable. Indeed, $(u\vee v)t\le z$ is equivalent to $u,v\le t\to z$, hence to $ut\vee vt\le z$. In particular multiplication is monotone. Since $1$ is top, $uv\le u\wedge v$. It follows that $y\le r$ and $x\le s$, so $j\le d$. We will also use
$$
jr=xr\vee yr\le y,\qquad js=xs\vee ys\le x. \tag{1}
$$

**The residuals do not join to the top.** If $d=1$, then $s\to r=r$. In fact $r\le s\to r$, and $t=s\to r$ satisfies $t=tr\vee ts\le r$. Similarly $r\to s=s$. But then
$$
m=mr\vee ms\le xr\vee ys\le m,
$$
which proves (C) at this pair. Thus $d<1$. In particular $x,y$ are incomparable, since otherwise one residual would be $1$.

**Suppose the algebra has at most six elements.** We first show that $j<d$. If $j=d$ then (1) gives $rs\le m$. Each term on the right of (C) is at most $r\wedge s$. For instance $x(s\to r)\le s(s\to r)\le r$ and $x(s\to r)\le x\le s$. By (P), the whole right side is at most $rs\le m$. If $m=0$, equality follows, a contradiction.

Otherwise the six distinct elements $0,m,x,y,j,1$ exhaust the lattice. We have $y\le r\le j$ and $x\le s\le j$. If $r=j$ then $x\le r\wedge s=rs\le m$, impossible. Similarly $s\ne j$, leaving $r=y$ and $s=x$. Now $s\to r=y$ and $r\to s=x$, so the right side of (C) equals $xy=rs=r\wedge s=m$. This proves $j<d$.

**The operations are forced.** The six elements $0,x,y,j,d,1$ are distinct. This proves the lower bound, and if there are exactly six, these exhaust the algebra and $m=0$. At least one of $r,s$ must equal $d$ because all elements strictly below $d$ lie below $j$. If $r=d$ and $s<d$, then $s\le j$ and
$$
x\le s=r\wedge s=rs\le rj\le y,
$$
a contradiction. Interchanging $x,y$ gives $r=s=d$. Therefore $d^2=d$ by (P), and (1) gives $jd\le m=0$. Every product of two proper elements other than $d^2$ is bounded by $jd$.

Sending $x,y,j$ to $a,b,c$ and fixing $0,d,1$ now preserves and reflects order and preserves multiplication. The order determines the endpoints and the two lattice operations. Adjunction determines every residual as the greatest allowed multiplier. This proves uniqueness in the full signature. $\square$
