# Interpolating endomorphisms with prescribed composites

Let $S=\operatorname{End}(A)$ for a nonempty independence algebra, with functions [acting on the right](PROOF.md). A witness of positive lag $m$ from $a$ to $b$ is a pair $g,h\in S$ with
$$
 ag=gb,\qquad bh=ha,\qquad gh=a^m,\qquad hg=b^m.
$$
A ladder of length $m$ consists of $a_0=a,\ldots,a_m=b$ and pairs $(u_i,v_i)$ with $u_iv_i=a_{i-1},\ v_iu_i=a_i$ for $1\le i\le m$. Its composites are $u_1\cdots u_m$ and $v_m\cdots v_1$.

**Theorem.** Shift equivalence $\sim_w$ and the transitive closure of primary conjugacy $\sim_p^*$ coincide at every rank. For a related pair let $\lambda$ be the least positive lag and $d$ the least positive ladder length. Then
$$
                 \lambda\le d\le \lambda+\lfloor\lambda/2\rfloor .
$$
At infinite rank, **every** prescribed lag pair is realized by a ladder of the same length with exactly those composites. In particular $d=\lambda$ there. The finite-rank upper bound is optimal over independence algebras for each $\lambda$, since sets with no operations already attain it.

The [transformation result](https://github.com/alvinhhh/solved-conjectures/blob/84c8577c8146a03a45e3f3931014cfdfa642159f/results/transformation-lags/SHARP.md) gives those examples and the two-coordinate construction on sets. To extend that construction we must close the pairs under algebra operations, decide when that closure fits inside $A$, and control rank loss under the two coordinate maps. We give the full upper-bound argument here. See also the [fixed-lag criterion](QUOTIENT.md) and [group-bound criterion](STABLE.md).

## Reduction to four models

Each ladder has a lag pair as its composites. Indeed $a_{i-1}u_i=u_i a_i$ and $a_i v_i=v_i a_{i-1}$. Cancelling the middle pair by its round-trip equation, then moving that endomorphism to the outside by intertwining, shows inductively that the two round trips have values $a^m,b^m$. This proves the lower bound.

Use [Araújo, Bentz, Cameron, Kinyon and Konieczny, *Matrix theory for independence algebras*, Theorem 2.10](https://doi.org/10.1016/j.laa.2022.02.021), also [Grau, Proposition I.5.10 and the models on pp. 53–54](https://etheses.whiterose.ac.uk/id/eprint/33804/1/GRAU-Aspects_of_endomorphism_monoids_of_certain_algebras.pdf#page=63). Up to a relabeling one can give $A$ one of four signatures with the same endomorphism monoid. We construct all the auxiliary algebras in the chosen model. Whether the rank is infinite is preserved. Indeed every nonempty subalgebra is an endomorphism image by extending a basis and retracting, and infinite rank is equivalent to having finite strict chains of such images of unbounded length. A one-element monoid needs no argument, since all the equations then hold identically.

In the quasifield case the rank is two and singletons are closed, so every pair of distinct points is a basis. Thus every endomorphism is constant or invertible. If a lag pair joins units, $g,h$ are units, and we can use $m-1$ copies of $(1,a)$ followed by $(g,g^{-1}a)$. The reverse composite is $g^{-1}a^m=h$. If one endpoint is constant, the other must be constant too. Now $a^m=a,\ b^m=b$, so $(g,h)$ itself gives a primary step. When $h$ is constant append $m-1$ copies of $(1,b)$, using $bh=h$. Otherwise $g$ is constant and we prepend $m-1$ copies of $(a,1)$, using $ag=g$. These choices preserve both composites.

For each of the remaining models put $\kappa=\operatorname{rank} A$ in that model. Here are the subalgebras of the direct square needed below.

* **Free group action.** The named constants form an invariant subset $C$, and the action on $A\setminus C$ is free. In the square, take an invariant set containing the diagonal $\Delta C$ and having no other pair in $C\times C$. All remaining orbits are free because at least one coordinate is outside $C$. A basis chooses one point on each of those orbits.
* **Linear.** For a vector space $V$ over a division ring with a named subspace $V_0$, take a subspace of $V^2$ containing $\Delta V_0$. Its rank is its dimension modulo $\Delta V_0$, with a basis given by any lifts of a quotient basis.
* **Affine.** The basic operations on $V$ are affine combinations followed by translations by elements of $V_0$. In the square these translations are diagonal. A nonempty subalgebra is an affine subspace whose direction $W$ contains $\Delta V_0$. Indeed, after choosing one base point, the ternary operation $x-y+z$ and binary affine combinations make the differences a vector space. A basis consists of the base point and points whose differences from it lift a basis of $W/\Delta V_0$. The rank is $1+\dim(W/\Delta V_0)$.

In each case these basis descriptions apply to $A$ itself with the undoubled data. They give independent sets with the exchange and extension properties directly. In particular the image of a generating set generates the image, and a subalgebra of the indicated form of rank at most $\kappa$ embeds as a retract of $A$. For the action match free orbits, taking $(c,c)$ to $c$. For the two vector models identify the diagonal named subspace or translation space with $V_0$ and match the indicated basis to part of a basis of $A$. In the affine case first match base points. To retract, fix the embedded subalgebra and send remaining basis points to any one point of it.

## An exact test for one prescribed witness

For $0\le i\le m$ form the two images and their generated subalgebra in the square,
$$
 L_i=\{(xa^i,xg):x\in A\},\qquad
 R_i=\{(yh,yb^{m-i}):y\in A\},\qquad
 Z_i=\langle L_i\cup R_i\rangle .
$$
The two relations
$$
                    p a^{m-i}=q h,\qquad p g=q b^i
                     \tag{1}
$$
hold for $(p,q)$ in either image by the lag equations. They continue to hold on $Z_i$, since they are equalities of homomorphisms. In the action model two coordinates in $C$ must therefore agree. This prevents the appearance of extra nonfree orbits. All the $Z_i$ have the form just described.

**Test.** A ladder in $S$ realizing $(g,h)$ at length $m$ exists exactly when every $Z_i$ has rank at most $\kappa$.

For necessity, map the carrier at stage $i$ to the square by
$$
                    z\longmapsto (zv_i\cdots v_1,\ z u_{i+1}\cdots u_m).
$$
Empty products mean identities. Feeding in $xu_1\cdots u_i$ and $yv_m\cdots v_{i+1}$ shows that its image contains $L_i$ and $R_i$. The image also satisfies (1), by using the round trips of the initial and final subladders and intertwining. It thus has the indicated model form, is generated by at most $\kappa$ points, and contains $Z_i$.

For sufficiency, $Z_0$ is the graph of $g$ and $Z_m$ is the reversed graph of $h$. Identify them with the original endpoints using the first and second projections respectively. On each $Z_i$ use $c:(p,q)\mapsto(pa,qb)$. From stage $i$ to $i+1$ apply $a$ to just the first coordinate, and in reverse apply $b$ to just the second. These are homomorphisms into the claimed stages. Indeed, the forward map sends $L_i$ onto $L_{i+1}$ and $R_i$ into $R_{i+1}$ via $y\mapsto yb$, and the reverse map sends $R_{i+1}$ onto $R_i$ and $L_{i+1}$ into $L_i$ via $x\mapsto xa$. Both round trips are $c$. The forward composite keeps the second coordinate and the reverse composite keeps the first, giving exactly $g,h$.

Embed each stage by $e_i:Z_i\to A$ with retraction $r_i:A\to Z_i$, so $e_i r_i=1_{Z_i}$, using the specified identifications at the endpoints. Replace an arrow $f$ from stage $i$ to $j$ by $r_i f e_j$. The adjacent embeddings and retractions cancel. This gives the required ladder on $A$.

Each image in the definition of $Z_i$ is generated by at most $\kappa$ elements. Thus infinite $\kappa$ gives the claim immediately by $\kappa+\kappa=\kappa$.

## A uniform bound at finite rank

Suppose $\kappa=n<\infty$ and write $I_i=L_i\cap R_i$. The two images are $c$-invariant in the forward sense and
$$
                   L_i c^{m-i}\subseteq R_i,\qquad R_i c^i\subseteq L_i .
                      \tag{2}
$$
Use $y=xg$ and $x=yh$, respectively. In particular $I_i$ is nonempty. We show that if $r,s\ge0$ and $r+s\ge m-1$, at least one of the two pairs
$$
               (gb^r,h)\text{ at lag }m+r,\qquad
               (g,ha^s)\text{ at lag }m+s
$$
passes the test.

For the first pair the required stage at $r+i$ is $\langle L_i c^r\cup R_i\rangle$. At earlier stages $\ell<r$ it lies on the graph of $a^{r-\ell}g$, since $ha^{r-\ell}g=b^{m+r-\ell}$. For the second pair the stage at $j\le m$ is $\langle L_j\cup R_j c^s\rangle$. At later stages $\ell>m$ it lies on the reversed graph of $b^{\ell-m}h$, since $gb^{\ell-m}h=a^\ell$. Graphs are subalgebras of rank $n$, so failures can occur only at the displayed joins.

Write $\alpha_i=n-\operatorname{rk}L_i,\ \beta_i=n-\operatorname{rk}R_i$. If both choices fail, choose offending indices $i,j$ in the first and second joins. Equation (2) forces $i<m-r$ and $j>s$, so $i<j$. Set
$$
 D=\langle I_i\cup L_i c^r\rangle\subseteq L_i,\qquad
 H=\langle I_j\cup R_j c^s\rangle\subseteq R_j .
$$
Then
$$
 e=\operatorname{rk}D-\operatorname{rk}I_i>\beta_i,\qquad
 f=\operatorname{rk}H-\operatorname{rk}I_j>\alpha_j .
$$
For instance, a basis of $I_i$ extends to a basis of $D$ by adding $e$ points. These added points together with a basis of $R_i$ generate the first offending join. The other inequality follows by the same argument with $H,L_j$.

Advance only the first coordinate by $a^{j-i}$. This sends $L_i$ onto $L_j$, $R_i$ into $R_j$, and $D$ into $I_j$ since $j\ge m-r$. Under a surjective homomorphism $P\to Q$ of these finite-rank algebras the rank loss on any nonempty subalgebra $B$ is at most $\operatorname{rk}P-\operatorname{rk}Q$. Indeed, extend a basis of $B$ to one of $P$. The images of the added points together with a basis of the image of $B$ generate $Q$. Hence
$$
             \operatorname{rk}I_i+e\le\operatorname{rk}I_j+\alpha_j-\alpha_i.
$$
Advancing just the second coordinate by $b^{j-i}$ sends $R_j$ onto $R_i$ and $H$ into $I_i$ since $i\le s$. Therefore
$$
             \operatorname{rk}I_j+f\le\operatorname{rk}I_i+\beta_i-\beta_j .
$$
Adding contradicts $e+f>\beta_i+\alpha_j$. Taking $r=s=\lfloor m/2\rfloor$ proves the upper bound and finishes the proof.
