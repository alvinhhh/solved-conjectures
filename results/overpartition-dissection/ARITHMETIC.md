# A prime factor test for the progression

We use the [product formula](PROOF.md) in characteristic three.

For $m\equiv5\pmod8$, $m>0$, write $R(m)=\overline P_{32,3}(27(m-5)/8+13)$. The stronger identity gives
$$
 R(m)\equiv\#\{(x,y)\in\mathbb Z_{>0}^2:2x^2+3y^2=m\}\pmod3.
$$
Indeed both $x,y$ must be odd by reduction modulo 8, and setting $x=2a+1,y=2b+1$ gives exactly $m=5+8(a(a+1)+3b(b+1)/2)$. For any prime $p\ge5$ for which $-6$ is a quadratic nonresidue, and every $j\ge0$,
$$
 R(p^{2j}m)\equiv R(m)\pmod3,\qquad
 v_p(m)\ \text{odd}\quad\Longrightarrow\quad R(m)\equiv0\pmod3.
$$
If $p\mid 2x^2+3y^2$ and $p\nmid y$, then $(2x/y)^2=-6\bmod p$, a contradiction. Thus $p$ divides both coordinates. Division by $p$ gives the bijection on representations, and $p^2\equiv1\bmod8$ preserves the index domain. In particular each such prime gives $p-1$ zero progressions in $n\bmod p^2$ for $\overline P_{32,3}(27n+13)$, by requiring $p\mid 8n+5$ but $p^2\nmid 8n+5$.

## Necessary and sufficient conditions

In fact this representation count has an elementary product formula. Let $m=8n+5$ and write $e_p=v_p(m)$. Among the primes $p\ge5$ dividing $m$, call a prime split if $-6$ is a quadratic residue modulo it, and inert otherwise. Then
$$
 2\overline P_{32,3}(27n+13)\equiv
 \begin{cases}
 0 & \text{if some inert prime has odd }e_p,\\
 \displaystyle\prod_{p\ {\rm split}} (e_p+1) &\text{otherwise}
 \end{cases}\pmod3.
$$
Thus vanishing occurs **exactly** when an inert exponent is odd or a split exponent is $2\bmod3$. The exponent of 3 contributes no factor. In particular the two nonzero residues both occur infinitely often. Taking $8n+5=5\cdot9^j$ gives residue 1 and taking $8n+5=125\cdot9^j$ gives residue 2, for every $j\ge0$, because $-6$ is a square modulo 5.

Here is a self-contained argument for the product formula. Let $Q(x,y)=2x^2+3y^2$, let $M>0$ be $5\bmod8$, and let $\rho(M)$ count roots of $b^2\equiv-6\bmod M$. We claim that there are $\rho(M)/2$ primitive positive representations by $Q$.

A primitive signed representation extends by Bézout to the first column of an integral matrix of determinant 1. Applying this substitution to $Q$ gives
$$
 M X^2+2bXY+cY^2,\qquad Mc-b^2=6.
$$
Changing the second column adds a multiple of the first and shifts $b$ by the corresponding multiple of $M$. Conversely each root gives this positive definite integral form with $c=(6+b^2)/M$. Every such form is equivalent under determinant-one substitutions to $Q$. To see this, choose a primitive vector with the least positive represented value $a$, extend to a basis of determinant 1, and adjust the second column until the form becomes $aX^2+2b'XY+c'Y^2$ with $|b'|\le a/2$. Since $c'\ge a$, one has $6=ac'-(b')^2\ge3a^2/4$, whence $a=1$ or 2. If $a=1$ the form is $X^2+6Y^2$, which cannot represent $5\bmod8$. If $a=2$, integrality of $c'$ forces $b'=0$ and $c'=3$.

Consequently every root occurs. Two substitutions giving the same root can be adjusted to the same $b$, hence to the identical form, so they differ by a determinant-one automorphism of $Q$. These automorphisms are just $\pm I$, since the only vectors of norm 2 are $\pm(1,0)$, and orthogonality fixes the other column up to the prescribed orientation. Each positive representation has four signed versions, none with zero coordinates, giving two roots after simultaneous sign identification. This proves the claim.

Now divide out the common divisor $g$ of the coordinates. Since $m$ is odd, all $m/g^2$ remain $5\bmod8$. Twice the number of positive representations is therefore
$\sum_{g^2\mid m}\rho(m/g^2)$.
This factors by the Chinese remainder theorem. At a split prime there are two roots at every positive exponent, since each root modulo $p^a$ has a unique lift $b+jp^a$ modulo $p^{a+1}$ by the invertibility of $2b\bmod p$. At an inert prime there are none. At 3 there is one root modulo 3 and none modulo 9. With $\rho(1)=1$, summing over exponents $e_p,e_p-2,\ldots$ gives the displayed factors. This proves the classification without using class number tables.
