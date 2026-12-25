# A diassociative van Rees loop that fails the Moufang identity

[Question and verification](README.md) · [Lean theorem](../../lean/ReesAnswer.lean) · [Exhaustive check](verify.py)

**Theorem.** There is a commutative van Rees loop of order $243$ in which every two elements generate a group, but the Moufang identity fails. This answers [Kinyon and Wanless, Problem 3](https://arxiv.org/pdf/1103.0054v2#page=9) negatively.

The construction uses two successive central coordinates. The first four coordinates supply a nonassociative quotient. The last coordinate preserves addition on each two-generator subloop and changes a product involving three independent generators.

## Multiplication

Work over $K=\mathbb F_3$. For $P=(x,y,z,w,r)$ and $Q=(u,v,m,t,s)$ put

$$
\begin{aligned}
D(P,Q)&=(x-u)(ym-zv),\\
E(P,Q)&=(y-v)(wm-zt)\\
&\quad +xm\bigl(z(y^2-yv-v^2)+my^2\bigr)\\
&\quad +uz\bigl(m(v^2-vy-y^2)+zv^2\bigr),\\
P*Q&=(x+u,y+v,z+m,w+t+D(P,Q),r+s+E(P,Q)).
\end{aligned}
$$

Both corrections are symmetric. The zero vector is a two-sided identity. Given $P$ and $P*Q$, subtraction recovers $u,v,m$, then $t$, then $s$, so every translation is a bijection. Also $P*P=-P$ and $P*(-P)=0$ by substitution.

## Failure of the Moufang law

Write $X,Y,Z$ for the first three coordinate vectors. Direct multiplication gives

$$
\begin{aligned}
(X*Y)*(Z*X)&=(2,1,1,0,1),\\
(X*(Y*Z))*X&=(2,1,1,0,0).
\end{aligned}
$$

For example $X*Y=(1,1,0,0,0)$ and $Z*X=(1,0,1,0,0)$, so the term $xm^2y^2$ contributes $1$ on the left. On the right, $X*(Y*Z)=(1,1,1,0,0)$, and multiplying by $X$ adds no correction. In contrast, $(X*Y)*Z$ has fourth coordinate $1$, showing the nonassociativity of the four-coordinate quotient. Thus the usual identity $(xy)(zx)=(x(yz))x$ fails.

## Every two elements generate a group

Scalar multiplication below is ordinary coordinatewise scaling. For fixed $P,Q$ define

$$
h(a,b)=(aP)*(bQ) \qquad (a,b\in K).
$$

The key calculation is

$$
h(a,b)*h(c,d)=h(a+c,b+d). \tag{1}
$$

The image contains $0,P,Q$ and is an associative group, because (1) makes it a homomorphic image of the additive group $K^2$. Equivalently, the two products of three image elements are each the image of the sum of the three arguments. Negating the argument supplies inverses. This is a subloop since the solutions of the two division equations in that group are unique in the ambient loop. Its elements are products of powers of $P,Q$, so it is exactly their generated subloop. In particular this argument also covers a repeated or zero generator.

## Every loop isotope has exponent three

Two further polynomial identities suffice.

$$
\begin{aligned}
(-P)*(P*R)&=R, \tag{2}\\
P*((-Q)*(P*R))&=Q*((-P)*(Q*R)). \tag{3}
\end{aligned}
$$

In division-free form, if $Q*A=P*R$ and $P*B=Q*R$, then $P*A=Q*B$. Indeed (2) expresses $A,B$ as the inner products of (3). This implication is invariant under independent bijections on the rows, columns and symbols. The row variables are $P,Q$ and the column variables are $A,B,R$. The transposed implication holds too by commutativity and transfers to the transposed isotope.

Now let $\circ$ be any loop isotope with identity $e$. In its row implication set $P=A=x$ and $Q=R=e$. Take $B$ to solve $x\circ B=e$. Both premises hold, so $x\circ x=e\circ B=B$. Hence $x\circ(x\circ x)=e$. The transposed implication gives $(x\circ x)\circ x=e$. This is exactly the all-isotopes condition in [Theorem 1(4)](https://arxiv.org/pdf/1103.0054v2#page=1).

## Reproducing the polynomial calculations

Here are explicit instructions for verifying (1)–(3) without enumerating any isotopes. They also specify a short independent calculation in a polynomial ring. Use polynomials over $K$ in the entries of the points and, in (1), $a,b,c,d$. In the following recipe $M$ is the five-entry formula above.

~~~text
A = M(aP, bQ)
B = M(cP, dQ)
C = M((a+c)P, (b+d)Q)
U = M(P, R)
V = M(Q, R)
left  = M(P, M(-Q, U))
right = M(Q, M(-P, V))
~~~

Expand the entries of the differences below using distributivity. For a power of any scalar variable replace exponent $j>0$ by $1+((j-1)\bmod 2)$, since $u^3=u$ in $K$. Collect equal monomials and reduce coefficients modulo three. The first three entries vanish by addition alone. The remaining entries reduce as follows.

| Difference | Fourth | Fifth |
|---|---:|---:|
| $M(A,B)-C$ | 0 | 0 |
| $M(-P,U)-R$ | 0 | 0 |
| $\mathrm{left}-\mathrm{right}$ | 0 | 0 |

For instance the fourth coordinate in (1) reduces after factoring out $ym-zv$ to
$$
ab(ax-bu)+cd(cx-du)+(ad-bc)((a-c)x+(b-d)u)
-(a+c)(b+d)((a+c)x-(b+d)u)=0
$$
in characteristic three. The term $ad-bc$ is the determinant from the second and third entries of $A,B$. In the fifth coordinate the fourth entries must already include their $D$ corrections.

[ReesLines.chart_add](../../lean/ReesLines.lean) checks (1) and [ReesProduct.cancel and braid](../../lean/ReesProduct.lean) check (2) and (3) by polynomial arithmetic. The [separate exact checker](verify.py) instead forms the table, closes every generating pair and checks associativity on every resulting subloop. It checks both translation conditions of Theorem 1(5) and the displayed Moufang failure. Neither argument assumes that the example has least possible order.
