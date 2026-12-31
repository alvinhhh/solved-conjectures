# An extension to regular semigroups

This extends the shift comparison in [the inverse-semigroup argument](PROOF.md) under explicit ideal hypotheses. Compare [Kim and Roush, Proposition 5](https://dml.cz/bitstream/handle/10338.dmlcz/129517/MathSlov_44-1994-3_6.pdf#page=5), which uses a left-ideal order hypothesis together with a descending chain condition on right ideals.

## A sufficient two-sided intersection assumption

Take a regular semigroup $S$ and put $M=S^1$. Assume on each side that intersections of two principal ideals, when nonempty, are principal. This hypothesis on right ideals concerns $pM\cap qM$ and the other one concerns $Mp\cap Mq$. No descending chain assumption.

Under these assumptions the following are equivalent for $a,b\in S$.

1. One can get from $a$ to $b$ by a finite sequence of factor swaps with factors in $M$.
2. There are $x,y\in M$ and $m\ge 1$ such that $ax=xb,\ by=ya,\ xy=a^m,\ yx=b^m$.
3. There are $x\in M$ and $m\ge1$ such that
   $$
       ax=xb,\qquad a^m\in xM,\qquad b^m\in Mx .
   $$

A witness in 3 gives a path of length at most $4m-1$. If desired one can just assume that the particular intersections in the proof are principal. The proof needs idempotent generators for those ideals, the corresponding powers and the two ideals of $x$, as supplied by regularity.

## Proof

The implications 1 to 2 to 3 use only multiplication as in [the inverse-semigroup proof](PROOF.md).

For right ideals call $p$ a projection onto $U$ when $p^2=p$ and $U=pM$. A principal right ideal $wM$ has such a generator $ww'$ for an inner inverse $w'$ of $w$. Each projection acts identically on its ideal by left multiplication. In particular, if $p,q$ project onto $U,V$ with
$$
                         aU\subseteq V\subseteq U ,
$$
then $qap=ap$ and $pq=q$, so
$$
                         ap=q(ap)\ P\ (ap)q=aq .
$$
This uses no commutation of idempotents and works with arbitrary choices of projections.

Suppose $e$ is idempotent, $a(eM)\subseteq eM$ and $a^mM\subseteq eM$. Write $A_j=a^j M$ and $I_j=A_j\cap eM$ for $0\le j\le m$. The intersections contain $A_m$ so they are nonempty. The two chains $A_j$ and $I_j$ descend and multiplication on the left by $a$ sends each term into the next. There is also the crossing
$$
                   a A_{m-1}=A_m\subseteq I_{m-1}\subseteq A_{m-1}.
$$
Use the first chain from $A_0=M$ to $A_{m-1}$, cross over and traverse the second chain in reverse to $I_0=eM$. Use $1$ and $e$ at the two endpoints. This gives at most $2m-1$ swaps from $a$ to $ae$. The construction allows repeated ideals with separately specified endpoint projections. In the opposite monoid the analogous statement gives at most $2m-1$ swaps from $b$ to $fb$ if $(Mf)b\subseteq Mf$ and $Mb^m\subseteq Mf$.

Take a mutual inverse $x'$ of $x$, put $e=xx'$ and $f=x'x$. The conditions in 3 give $a^mM\subseteq eM$ and $Mb^m\subseteq Mf$. The intertwining equality gives $a(xM)\subseteq xM$ and $(Mx)b\subseteq Mx$, so both path bounds apply. Finally
$$
            x(x'ae)=eae=ae,\qquad (x'ae)x=x'ax=fb .
$$
All intermediate vertices belong to $S$. This proves 3 to 1 and the bound.

## Bound with image joins

If on each side the joins of principal ideals exist among principal ideals and left and right translations preserve the respective binary joins, the right chain can instead be $A_j\vee eM$ for $0\le j\le m$. It starts at $M$, ends at $eM$ and each term is mapped into the next. The dual construction and the middle swap give $2m+1$ moves. This argument does not require the intersections.

## Scope and limitations

The meet proof specializes to inverse semigroups, where $pM\cap qM=pqM$ for commuting idempotents, but the inverse argument gives the better $4m-2$ bound and also controls single swaps. The present argument gives equality of the two closure notions. Transitivity of a single swap requires an additional test.

One can weaken the principal intersection hypothesis to interpolation. On each side assume that for principal ideals $L_1,L_2,H_1,H_2$ with $L_i\subseteq H_j$ for all $i,j$, some principal ideal $U$ satisfies $L_i\subseteq U\subseteq H_j$ for all $i,j$. For the right chain choose principal ideals $U_0=eM$ and, inductively, $U_{j+1}$ containing the two principal ideals $aU_j$ and $A_m$ and contained in $U_j$ and $A_{j+1}$. All four inclusions needed to ask for this follow from $aU_j\subseteq U_j$, $A_m\subseteq U_j\subseteq A_j$ and $j+1\le m$. Invariance follows from $aU_{j+1}\subseteq aU_j\subseteq U_{j+1}$. Stop when $U_{m-1}$ has been chosen and use the same crossing. The dual two-by-two interpolation property suffices on the left. This does not show that arbitrary regular semigroups have those interpolants.
