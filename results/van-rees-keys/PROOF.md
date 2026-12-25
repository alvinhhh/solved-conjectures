# Two isotopy classes from one van Rees loop

[Question and scope](README.md) · [Lean proof](../../lean/KeyAnswer.lean) · [Comparison](../../lean/KeyComparison.lean) · [Table checks](verify.py)

**Theorem.** There is a van Rees loop on $\mathbb F_3^4$ for which the column construction of [Kinyon and Wanless, Theorem 11](https://arxiv.org/pdf/1103.0054#page=12) gives two isomorphism classes of Steiner quasigroups. The classes have 27 and 54 keys, respectively, and are distinct even up to isotopy. This gives negative answers to both parts of their Problem 5.

Changing the first coordinate of the key from zero to one destroys an identity involving two rows. The key point is that the identity survives independent permutations of the rows, columns and symbols.

## A row test

Write $xy$ for the value of a quasigroup on $(x,y)$. Consider the implication

$$
 ya=xz,\quad xb=yz\qquad\Longrightarrow\qquad xa=yb. \tag{1}
$$

An isotopy from one operation to another consists of three bijections $A,B,C$ with $A(x)\circ B(y)=C(xy)$. In (1), $x,y$ only occur as row labels and $a,b,z$ only as column labels. Pull back these two sets of labels by $A$ and $B$, respectively, and cancel $C$ in the equalities. This proves invariance of (1) under isotopy. It also proves invariance of the transposed test.

These are the two identities of [Kinyon and Wanless, Theorem 2](https://arxiv.org/pdf/1103.0054#page=3) after substituting the unique solutions for $a,b$. Here is a direct connection with the definition of a van Rees loop.

* If both tests hold, they hold in every loop isotope. In a loop put $y=e$, the neutral element. For any $v$ take $z=xv$, $a=x(xv)$ and $b=v$. This gives $x(x(xv))=v$. The transposed test gives the same assertion on the right. In particular both cubes of $x$ are $e$.
* Conversely, suppose both cubes in every loop isotope equal its neutral element. With $y,z$ fixed, use the principal isotope $u\circ v=(u/z)(y\backslash v)$ with unit $yz$. Set $s=xz$. Under the hypotheses of (1), $s\circ s=xa$ and $s\circ(yb)=xb=yz$. Since $s\circ(s\circ s)=yz$, cancellation gives $xa=yb$. Transposition gives the other test.

For a Steiner quasigroup, every row is an involution and multiplication is commutative. Thus both tests reduce to the single braid

$$
 p\circ(q\circ(p\circ r))=q\circ(p\circ(q\circ r)). \tag{2}
$$

In particular we may use (2) to separate Steiner quasigroups under isotopy, even though an arbitrary isotope need not be Steiner.

## The loop

All arithmetic below is in $\mathbb F_3$. Put $P=(x,y,z,t)$, $Q=(u,v,w,h)$, and $D=xv-yu$. Define

$$
 M(P,Q)=(x+u,\ y+v,\ z+w+xD,\ t+h+z(u+x)D+w(xD+y(1-x^2)-z)). \tag{3}
$$

The neutral element is $0$. Given the product and either input, recover the other input in coordinate order, since each unknown coordinate has coefficient one once the preceding coordinates are known. Write $PQ=M(P,Q)$. The identities to verify are

$$
\begin{aligned}
 P(P(PQ))&=Q,& ((QP)P)P&=Q,\\
 P(Q(Q(PR)))&=Q(P(P(QR))),&
 (((RP)Q)Q)P&=(((RQ)P)P)Q.
\end{aligned} \tag{4}
$$

A polynomial check is given below. The first two identities say $P\backslash Q=P(PQ)$ and $Q/P=(QP)P$. The remaining two give (1) and its transpose. Thus (3) is a van Rees loop.

For a column key $K=(a,b,c,d)$ its operation is exactly

$$
 X \ast_K Y=(X/K)((Y/K)\backslash X). \tag{5}
$$

For completeness, write $X=PK,\ Y=QK$ and put $V=Q\backslash(PK)$. Then $X \ast_K Y=PV$. Idempotence follows by taking $P=Q$, and (1) gives commutativity. To check the involution, let $U=(PV)/K$. Then $(PV)\ast_K X=U(P\backslash(PV))=UV$. The transposed test says $((PV)/K)V=((PK)/V)K=QK$. This proves the Steiner laws for every key.

## Removing three coordinates of the key

The following triangular permutation $T_K$ changes labels. Put

$$
\begin{aligned}
 Z&=z+x^2y+axy-bx^2,\\
 H&=-a^2y^2+a^2yz-abxz+(ab-ac)xy\\
  &\quad +(b^2+bc+a^2b^2)x^2+(a^2-1)bx^2y,\\
 T_K(P)&=(x,y,Z,t+Z^2-y(1-x^2)Z+H).
\end{aligned}
$$

Recover $z$ by subtraction and then do the same for $t$. Write $P'=(x,y,z)$ and $Q'=(u,v,w)$. Define

$$
\begin{aligned}
 E_a(P',Q')&=-D^2+(uz-xw)D
      +a\big(xu(x+u)-a(x-u)^2\big)(v-y)^2,\\
 P\circ_a Q&=(-P'-Q',\ -t-h+E_a(P',Q')).
\end{aligned} \tag{6}
$$

The identity

$$
 T_K(P)\ast_K T_K(Q)=T_K(P\circ_a Q) \tag{7}
$$

follows by substituting (3) into (5) and reducing as below. It shows that the first coordinate $a$ suffices. Reflecting the first variable $(x,y,z,t)\mapsto(-x,y,z,t)$ identifies $\circ_a$ with $\circ_{-a}$, by (6). Thus all nonzero first coordinates give one isomorphism class.

## Why zero is different

Write $R=(i,j,k,l)$ and put

$$
 \Delta=(u-x)(j-y)-(v-y)(i-x).
$$

Both sides of (2) for $\circ_a$ have first three coordinates $P'+Q'-R'$. Their fourth coordinates, left minus right, differ by

$$
 \boxed{a(u-x)\Delta^2}. \tag{8}
$$

Here is a derivation. Suppress the primes. For any summand $E$ in (6), its contribution is

$$
 E(P,R)-E(Q,-P-R)+E(P,P+R-Q)
   -\big(\text{the same three terms with }P,Q\text{ exchanged}\big).
$$

This vanishes for a function of the difference of the arguments, since the three differences are $P-R,P+Q+R,Q-R$. It also vanishes for the square of any alternating bilinear form $B$. Indeed, writing $\alpha=B(P,Q),\ \beta=B(P,R),\ \gamma=B(Q,R)$, the first three terms give $\beta^2-(\alpha-\gamma)^2+(\beta-\alpha)^2$. Subtracting the exchanged expression yields $3(\beta^2-\gamma^2)=0$. Polarizing gives the same result for a product of two alternating forms. This treats $-D^2$, $(uz-xw)D$ and $-a^2(x-u)^2(v-y)^2$.

Only $a\,xu(x+u)(v-y)^2$ remains. A common translation by $s$ of both first coordinates changes $xu(x+u)$ by $s(x-u)^2-s^3$, so the change contributes zero. Translation of the second coordinates has no effect. Translate $(x,y)$ to $(0,0)$, which is allowed since $-P-Q$ commutes with common translations in characteristic three. The remaining contribution, apart from the factor $a$, is

$$
 ui(u-i)(v+j)^2-ui(u+i)(v-j)^2-u(u+i)(i-u)j^2
 =u(uj-vi)^2.
$$

Undoing the translation gives (8).

For $a=0$ the braid always holds. For $a\ne0$ take $P=0$, $Q=(1,0,0,0)$, $R=(0,1,0,0)$ in model coordinates. The difference is $a$. These systems cannot be isotopic by (1). Exactly $3^3=27$ keys give the first class and $2\cdot3^3=54$ give the other. The first class consists of van Rees quasigroups and the second contains none.

## Comparison with Liu's loop

[Yufeng Liu](https://hexagonmath.org/pdf/2612.04659v1#page=5) answered Problem 6 negatively using a different loop of order 81. In that example none of the keys gives a van Rees quasigroup. Liu left open whether changing the column there gives isomorphic systems.

Let $\diamond_K$ be (5) for [Liu's multiplication, equations (1)–(3)](https://hexagonmath.org/pdf/2612.04659v1#page=3). Set

$$
\begin{aligned}
 B_K(x,y)&=b(y+b)(1-x^2)+a(a-x)(1-y^2),\\
 C_K(x,y)&=b^2x^2+abxy-\big((a+b)^2+c+bx\big)y^2,\\
 U_K(P)&=(x,y-b,z+B_K(x,y),t+C_K(x,y)).
\end{aligned}
$$

This is a triangular permutation. Substitution gives $U_K(P)\diamond_K U_K(Q)=U_K(P\diamond_0 Q)$. Thus $U_L U_K^{-1}$ gives an isomorphism from column $K$ to column $L$. All 81 columns in that example give just one class.

## Verifying the coordinate calculations

All the identities used here are polynomial identities of functions on a finite field. The following reduction reproduces the computations in [KeyLoop](../../lean/KeyLoop.lean), [KeyLabels](../../lean/KeyLabels.lean) and [KeyComparison](../../lean/KeyComparison.lean). The [independent table test](verify.py) also checks (7) and the Liu isomorphisms by inverting rows and columns directly.

Represent each variable by a distinct indeterminate. Store a polynomial as a map from exponent tuples to coefficients modulo three. For a product, add exponent tuples, replace every positive exponent $m$ by $1+((m-1)\bmod 2)$, and add the products of coefficients at equal tuples. Drop zero coefficients. This preserves evaluations since $s^3=s$. Use the following substitutions, with $M$ the multiplication being tested.

~~~text
left(P, Q)   = M(P, M(P, Q))
right(P, Q)  = M(M(P, Q), Q)
column(K, X, Y) = M(right(X, K), left(right(Y, K), X))
~~~

For example, use $M(P,\mathrm{left}(Q,M(P,R)))$ for the left-hand side of the first braid in (4). The reduced left and right coefficient maps agree coordinate by coordinate. Here are the numbers of nonzero terms in each side and in the difference.

| Calculation | Each side | Difference |
|---|---|---|
| Either cube in (4) | 1, 1, 1, 1 | 0, 0, 0, 0 |
| Left braid in (4) | 3, 3, 11, 68 | 0, 0, 0, 0 |
| Right braid in (4) | 3, 3, 14, 109 | 0, 0, 0, 0 |
| Change of labels (7) | 2, 2, 15, 83 | 0, 0, 0, 0 |
| Change of labels for Liu | 2, 3, 39, 47 | 0, 0, 0, 0 |

[KeyAnswer](../../lean/KeyAnswer.lean) proves the negative answer using all loop isotopes. [KeyClasses](../../lean/KeyClasses.lean) proves the defect formula and the exact isomorphism and isotopy criteria. The argument makes no assertion that 81 is the least possible order.
