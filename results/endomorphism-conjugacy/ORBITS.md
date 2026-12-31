# Sharpness with any free action and named constants

Let $G$ be any group, $C$ any $G$-set of named constants, possibly empty, and $B$ an index set. On
$$
                     A=C\sqcup (G\times B)
$$
take the given action on $C$, the left regular action on each copy of $G$, and all the constants in $C$. The algebra rank is $|B|$. This is the action model of the [interpolation theorem](INTERPOLATION.md).

For each positive $m$ and all sufficiently large finite ranks, **every** integer $d$ from $m$ to $m+\lfloor m/2\rfloor$ occurs as the least positive primary length for two endomorphisms of least lag $m$. The threshold can be chosen independently of $G$ and $C$. The rank may be finite even when both $G$ and $C$ are infinite.

## A split projection

If $C$ is empty project each endomorphism to its map of free orbits, a transformation of $B$. Otherwise collapse all constants to a single point $*$ and each free orbit to its index, obtaining a transformation of $B\sqcup\{*\}$ fixing $*$. Images of orbits are orbits, so this defines a monoid homomorphism $\pi$ in either case.

It admits a monoid section. In the case with constants choose any $c_0\in C$. Lift a transformation $f$ by fixing all constants and setting
$$
       (k,i)\widehat f=
       \begin{cases}
        (k,i f)& i f\in B,\\
        k\cdot c_0 & i f=* .
       \end{cases}
$$
In the case without constants only the first branch occurs. This is equivariant, including when $c_0$ is not fixed by $G$. If a first map sends the index to $*$ then its value $k\cdot c_0$ is fixed by every subsequent lift. In all other cases the first coordinate $k$ is retained until the next map. Thus the lift preserves products and identity, and $\pi(\widehat f)=f$.

The equations for a ladder and for a lag pair are preserved by each homomorphism. Therefore **both minima are unchanged** on lifting a pair. Apply [the full and partial transformation spectrum theorem](https://github.com/alvinhhh/solved-conjectures/blob/84c8577c8146a03a45e3f3931014cfdfa642159f/results/transformation-lags/SPECTRUM.md), using the fixed-point representation of partial maps in the case with constants. Take the largest threshold among the finitely many choices for this $m$ in both versions. The interpolation theorem excludes any further positive lengths as minima at lag $m$.

## One extra orbit for prescribed composites

Here is a small obstruction which concerns the witnesses, not the distance between endpoints. Let $G$ have order two, let $C$ be one regular orbit of two named points, and put $B=\{1,\ldots,7\}$. Write $0$ for $*$. On the pointed quotient the four maps $a,b,g,h$ send $0,1,2,3$ to zero. Give the remaining values by
$$
\begin{array}{c|cccc}
 i&4&5&6&7\\ \hline
 (ia,ig)&(1,1)&(1,3)&(3,1)&(3,3)\\
 (ih,ib)&(1,2)&(2,1)&(2,3)&(3,2).
\end{array}
$$
All twofold products on the quotient are the constant map to zero, giving a lag-two pair. It lifts by the section. In the middle stage on $A$ the pairs of constants are diagonal. The eight displayed pairs of indices give eight distinct free orbits of pairs, each in the two-coordinate stage for the lifted maps, and exhaust the remaining pairs in it. The required rank is eight while $A$ has rank seven. The exact test rules out a two-step ladder **with these composites**.

A two-step ladder with different composites still connects the endpoints. On the quotient let $v$ fix $0,1,2,3$ and send the rest to zero. For $f=a,b$ we have $fv=f$ and $vf$ constant zero. Lift these two swaps and join at their common endpoint.
