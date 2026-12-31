# A counterexample and the optimal bound for cevian products

## Four conjectures, one obstruction

Let $a=BC\ge b=CA\ge c=AB$ in a nondegenerate triangle. From each vertex draw
the cevian through an interior point $P$, meeting the opposite side at $A_1$,
$B_1$ or $C_1$ respectively. Put

$$
X=PA\cdot PA_1,\qquad Y=PB\cdot PB_1,\qquad Z=PC\cdot PC_1.
$$

[Zeng, Fei and Yang, §4, p. 51](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/56/43/212#page=10)
propose the following bound in Conjecture 4 for positive real $x,y,z$
and every integer $n\ge1$.

$$
xX^n+yY^n+zZ^n <
\frac13\left(\frac34\right)^{n-1}
\left(\max(y,z)a^{2n}+\max(x,z)b^{2n}\right).
$$

Setting $n=1$ gives Conjecture 3. Setting $x=y=z=1$ gives Conjecture 2.
Making both substitutions gives Conjecture 1. All four assertions
therefore imply $X+Y+Z<(a^2+b^2)/3$.

The trouble is near the midpoint of the longest side. As $P$ tends to
that midpoint from inside, $B_1$ tends to $C$ and $C_1$ tends to $B$.
The sum tends to $a^2/2$, which exceeds the proposed bound when $a^2>2b^2$.
Here is a strictly interior witness with rational products.

$$
A=(0,1),\qquad B=(-2,0),\qquad C=(2,0),\qquad
P=(0,1/15)=\frac{A+7B+7C}{15}.
$$

The barycentric expression gives interiority. The side squares are
$a^2=16$ and $b^2=c^2=5$. Intersecting $y=(x+2)/30$ with $y=1-x/2$
gives $B_1$. Reflection in the vertical axis gives $C_1$.

$$
A_1=(0,0),\qquad B_1=(7/4,1/8),\qquad C_1=(-7/4,1/8).
$$

In particular $B_1-P=(7/8)(P-B)$, and similarly for $C_1$. Thus

$$
X=\frac{14}{225},\qquad
Y=Z=\frac78\left(4+\frac1{225}\right)=\frac{6307}{1800}.
$$

It follows that

$$
X+Y+Z=\frac{707}{100}>7=\frac{a^2+b^2}{3}.
$$

This settles all four conjectures in the negative. No limit is needed
to verify the counterexample. The [sharp replacement](SHARP.md) also
shows that the two statements involving powers are true for every
integer $n\ge2$.
