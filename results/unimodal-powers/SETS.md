# Which sets of powers are possible?

[Question](README.md) · [Distribution theorem](PROOF.md) · [Formal closedness proof](../../lean/PowersClosed.lean)

For a positive variable $X$, put
$$
 S_X=\{r\in\mathbb R:X^r\text{ is unimodal}\}.
$$

**Theorem.** These sets are exactly the closed subsets of $\mathbb R$ that contain $0$. Every such set can be realized by an atomless law supported on $[1,e]$ whose density is continuous and strictly positive on that closed interval. The extension by zero need not be continuous at the two endpoints.

## Closedness

The power zero always works. At a fixed nonzero $r$ the [secant argument](PROOF.md) proves that $r\in S_X$ if and only if, for every $h>0$ and every $x<y<z$,
$$
 M_h(y)e^{-ry}\ \ge\ \min\{M_h(x)e^{-rx},M_h(z)e^{-rz}\}.
$$
These are closed conditions in $r$. An intersection of closed sets, with zero added, is closed.

## Realization

Let $C$ be closed with $0\in C$. Use the decreasing bijection
$$
 L:(0,1)\longrightarrow\mathbb R,\qquad L(t)=\log\frac{1-t}{t}.
$$
Leave every point of $L^{-1}(C)$ fixed. In each component $(a,b)$ of the open complement, put $T(t)=a+b-t$. There are at most countably many components, including any adjacent to $0$ or $1$. Thus $T$ is measurable and preserves Lebesgue measure, by countable additivity and reflection invariance.

Since $L$ is absolutely integrable, so is $L\circ T$. Give $Z$ the density
$$
 g(t)=A\exp\left(\int_0^t L(T(u))\,du\right),\qquad 0\le t\le 1,
$$
with $A$ chosen to normalize it, and zero elsewhere. The primitive is absolutely continuous and bounded, so $g$ is continuous, bounded and bounded away from zero on its support. Set $X=e^Z$. Its density there is $g(\log x)/x$.

For $r\ne0$ the density of $X^r$ at $e^{rt}$ is
$$
 \frac{g(t)e^{-rt}}{|r|}.
$$
The coordinate $t\mapsto e^{rt}$ is strictly monotone in either direction. A single peak stays a single peak under reversal, and a strict valley stays a strict valley. On $(0,1)$ the tilted log density has derivative $L(T(t))-r$ almost everywhere.

* If $r\in C$, the point $s=L^{-1}(r)$ is fixed and each reflected interval remains on its side of $s$. The derivative is positive to the left and negative to the right. Absolute continuity gives a single peak.
* If $r\notin C$, then $s$ lies in a gap $(a,b)$. On this very gap the derivative is $L(a+b-t)-r$, strictly negative before $a+b-s$ and strictly positive afterwards. The resulting strict valley prevents unimodality. The density is continuous on both sides of the valley, so modifying its values on a null set cannot remove this obstruction. Equivalently, averages on three short disjoint intervals around two flanking points and the minimum have a strict dip.

This gives $S_X=C$. In particular, every relatively closed subset of $\mathbb R\setminus\{0\}$ occurs after the constant power is set aside.

## Sharpness of dense testing

A set $E$ of exponents forces unimodality of every power whenever all powers in $E$ are unimodal, uniformly over positive laws, exactly when it is dense in $\mathbb R$. Sufficiency follows from closedness. Otherwise apply the construction with $C=\overline E\cup\{0\}$, which is still proper. For example $C=\mathbb R\setminus(1,2)$ gives a positive variable whose integer powers are all unimodal but whose power $3/2$ is not.
