# The three strict inequalities

Let $x\ge1$ and put
$$
a=\sqrt{x-1},\qquad b=\sqrt x,\qquad c=\sqrt{x+1},\qquad d=\sqrt{x+2}.
$$
We prove a strict form of [Chesneau's equation (5), p. 25](https://www.ijopcm.org/Vol/2024/2024.3.2.pdf#page=7),

$$
L:=\frac23(d^3-b^3-c^3+a^3)
<\frac1b<
U:=\frac43(c^3-2b^3+a^3)<c-a.
$$

## The lower bound

A cubic identity measures the error of replacing $t^3$ by a quadratic
polynomial in $t^2$ near $b^2$. Set
$$
\begin{aligned}
E(t)&=8b^3(t^3-b^3)-12b^4(t^2-b^2)-3b^2(t^2-b^2)^2\\
&=-b^2(t-b)^3(3t+b).
\end{aligned}
$$

For $t\ge0$ the inequality $b^2(3t+b)\le(t+b)^3$ follows by subtracting,
since the gap is $t^2(t+3b)$. Thus $|E(t)|\le|t^2-b^2|^3$. In particular
$E(a)\le1$ and $E(c)\ge-1$.

On the other hand, $b<d<2b$ since $b^2=x\ge1$ and $d^2=b^2+2$.
We can bound the error at $d$ in the opposite direction, using
$$
4b^2(3d+b)-(d+b)^3=b^2(3b-d)+d(2b-d)(d+5b)>0.
$$
Hence $E(d)<-(d^2-b^2)^3/4=-2$. Combining the three estimates gives
$$
12b^2(bL-1)=E(d)-E(c)+E(a)<-2+1+1=0.
$$

## The two upper bounds

Write $s=a+c$ and $q=c-a$. Then $sq=2$ and $s^2+q^2=4b^2$.
In particular $s<2b$. Further, $s^2\ge2b^2$ and $s>b$.
The two gaps share the same square factor,

$$
\begin{aligned}
12(bU-1)&=(2b-s)^2(3s^2+4bs-8b^2),\\
6(q-U)&=(2b-s)^2(s+4b).
\end{aligned}
$$

To verify both identities, substitute
$U=\frac23(2b-s)(s^2+2bs-2b^2)$, obtained by expanding $a^3+c^3$.
Use $4=s^2(4b^2-s^2)$ in the first and $2q=s(4b^2-s^2)$ in the second.
The only factor whose sign needs checking is
$3s^2+4bs-8b^2>6b^2+4b^2-8b^2>0$. This proves the chain, including $a=0$.

[The integral proof](AVERAGES.md) gives the sharp leading constants and a
uniform improvement of the first inequality.
