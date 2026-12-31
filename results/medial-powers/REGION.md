# How far can the moving point range?

Keep $a=BC\ge b=CA\ge c=AB$ and $d=(b+c)/2$, but now allow **any point
inside the original triangle**. Put $u=PA,v=PB,w=PC$. There are two
exact tests for the inequality

$$
xu^p+yv^p+zw^p < \max(x,y)d^p+\max(y,z)a^p
$$

to hold for all positive real weights.

* For all real $p\ge1$ at once, the test is $u\le d$ and $u+v+w<d+a$.
* For any fixed real $p\ge2$, the test is just $u\le d$. In particular
  this is also the test for all such powers at once.

For both statements, take $x$ arbitrarily large with $y=z=1$ to see the
necessity of $u\le d$. Equal weights at $p=1$ give the other necessary
condition in the first statement. Since $v,w\le a$ everywhere in the
triangle, the [power and weight argument](PROOF.md) proves sufficiency
in the first statement.

For the second it suffices to show that throughout the **closed** set

$$
K=\triangle ABC\ \cap\ \{P:PA\le d\}
$$

the function $F(P)=PA^2+PB^2+PC^2$ is at most $d^2+a^2$, with strict
inequality for points inside the original triangle.

First check the straight portions of the boundary. At $A$ the value is
$b^2+c^2\le a^2+d^2$, and at $B$ it is $a^2+c^2\le a^2+d^2$.
On $BC$ we have $PB^2+PC^2\le( PB+PC )^2=a^2$. At the point $T$ of
$AC$ with $AT=d$, write $h=CT=(b-c)/2$. Then

$$
TB^2+TC^2-a^2 = 2h(h-a\cos C)\le0
$$

because $a\cos C=(a^2+b^2-c^2)/(2b)\ge b/2\ge h$.
Convexity now covers $AB$ and $AT$.

It remains to check the circular arcs. With $A$ as origin, on $PA=d$,

$$
F(P)=3d^2+b^2+c^2-2P\cdot(B+C).
$$

The direction of $B+C$ lies inside the angle at $A$, whose opening
is less than $\pi$. Along an arc within this angle the dot product is
$d\,|B+C|$ times the cosine of the signed angle from that direction.
Its minimum is at an endpoint, and every interior arc value strictly
exceeds the smaller endpoint value. The endpoints are on the sides,
already checked. This gives the claimed bound and strictness on any
arc inside the triangle. At every interior point of $K$ strict convexity
of $F$ gives strictness by restricting to a chord through the point.

Finally apply the power argument to $u^2,v^2,w^2$ with caps $d^2,a^2,a^2$,
strict sum bound $d^2+a^2$, and exponent $p/2\ge1$. The same weight
argument finishes the proof.

The distinction between the two tests matters when $b>c$. At $T$ the
strict triangle inequality gives $TB+TC>a$, so $F$ meets the squared
test there but the linear sum is too large. Moving a small distance
from $T$ toward an interior point with $PA<d$ preserves this failure
and yields an interior example with $PA<d$.
