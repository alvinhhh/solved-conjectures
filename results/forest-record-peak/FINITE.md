# Finite bounds for every maximizing index

Use the coefficient identity (1) from [the peak proof](PROOF.md) and the notation of [the log-concavity proof](CONCAVITY.md) up to (3). The argument below is another proof of the location theorem. It uses neither strict log-concavity nor a limit theorem.

Write $h_k=H_{k+1}-1$ and let $j$ be **any** maximizing index in the forest row of order $n\ge1$. Then
$$
 (j-1)^2-(2j-1)h_{j-1}\le n\le
 j^2-2j h_j + (2+3h_j)(1+h_j+j(j+1)/n).                  \tag{1}
$$
In particular these are rational tests at every order, including the exceptional rounding windows.

## Exact first difference

Fix $1\le k<n$. Write $p=1/n$, $t=1-(k+1)p$, $Q=k(k+1)p$, $h=h_k$,
$$
 B=(1-pD)^{n-k-1}/(1-x)=\sum_{i\ge0}b_i x^i,\qquad A=B/(1-x)=\sum_{i\ge0}a_i x^i.
$$
Set $a=a_{k-1}$, $c=a_k$, $z_i=[x^i]BD$, $v_i=[x^i]AD$, $u_i=[x^i]AD/(1-pD)$. The bounds on $b_i$ and the opposite-order sum estimate (3) in the log-concavity proof also hold at $k=1$. Only the expressions for $P_k$ and $P_{k+1}$ are needed here. In particular $1=b_0\ge\ldots\ge b_k\ge0$ and $kz_k\le h a$. Put
$$
 \Delta=(1-kp)P_{k+1}-P_k.
$$
This has the sign of $R(n,k+1)-R(n,k)$. Since $P_{k+1}=(k+1)c-tu_k$, $P_k=ka-v_{k-1}$ and $v_k-v_{k-1}=z_k$, direct subtraction gives
$$
 \Delta=(1-Q)c + (k b_k-z_k)+
       (2k+1-Q)p v_k-(1-kp)t(u_k-v_k).                      \tag{2}
$$

## Three finite estimates

First, for $1\le i\le k$ write $\phi_i=i/(i+1)$ and $G=xD'/(1-pD)$. Denote $q_i=[x^i]xB'/B=1-tG_i$. The previously established $q_i\ge1/(i+1)$ gives $0\le tG_i\le\phi_i\le1$. By $G=xD'+pDG$,
$$
 q_i-\frac1{i+1}=p\left((k+1)\phi_i-t[x^i]DG\right),
 \qquad 0\le t[x^i]DG\le h.
$$
Multiply by $b_{k-i}$ and sum. At the lower end this gives
$p((k+1)(a-z_k)-h a)\le k b_k-z_k$. For the upper end retain
$\phi_i\le k/(k+1)$ for each $1\le i\le k$, which gives
$$
 k b_k-z_k\le p(k+1)\sum_{i=1}^k \phi_i b_{k-i}\le pk a\le pk c.
$$
Since $k b_k\le a$ and $k z_k\le h a$, the deficit divided by $p$ is at most
$k b_k-a+(k+1)z_k+h a\le3h a$. In particular
$$
 0\le pkc-(k b_k-z_k)\le p(2+3h)c.                           \tag{3}
$$

Second, the recurrence $u_i=v_i+p[x^i]Du$ gives $u_i\ge v_i\ge0$ through degree $k$. By induction, $tu_i\le v_i$, since the preceding coefficients of $tu$ are bounded by $v_i$ and $t+ph\le1$. In particular
$$
 0\le(1-kp)t(u_k-v_k)\le p h v_k\le p h^2 c.                 \tag{4}
$$

Third, let $T=\sum_{j=1}^k j b_j$. From $q_i\le1/(i+1)+(k+1)p$ we get $j b_j\le z_j+(k+1)p a_{j-1}$. Thus $T\le v_k+Q c\le(h+Q)c$. For $1\le i\le k$, the tail $e_i=c-a_{k-i}$ is nonnegative, $(k-i)e_i\le T$ and $\sum_{i=1}^k e_i=T$ by counting each $b_j$ exactly $j$ times. Hence
$$
 0\le k(h c-v_k)=\sum_{i=1}^k\frac{k e_i}{i+1}
 \le\sum_{i=1}^k e_i+hT\le(1+h)(h+Q)c.                     \tag{5}
$$

## Consequences

Insert (3)–(5) into (2), using $1-Q+pk=1-k^2p$. The residual $p(1-Q)v_k$ lies between $-pQhc$ and $phc$. Since $pc>0$,
$$
 n-k^2+2k h-(2+3h)(1+h+Q)
 \le \frac{\Delta}{pc}\le n-k^2+(2k+1)h .                   \tag{6}
$$
For the lower estimate the total loss is
$2+3h+h^2+2(1+h)(h+Q)+Qh=(2+3h)(1+h+Q)$.
Apply (6) at $k=j$ where $\Delta\le0$, and at $k=j-1$ where $\Delta\ge0$. This gives (1). The missing left comparison for $j=1$ reads $0\le n$. For $j=n$, the right comparison follows from $2h_j\le j$ and $j(j+1)/n=j+1$.

Let $s=\sqrt n$. Since $h_k=O(1+\log k)$, the left side of (1) implies $j=O(s)$, and the right then implies $j\sim s$ together with the left. Completing the squares in (1) yields
$$
 j-1-h_{j-1}\le s+O((\log s)^2/s),\qquad
 j-h_j\ge s-O((\log s)^2/s).
$$
These inequalities first give $j=s+O(\log s)$. Both harmonic terms are therefore $\log s+\gamma-1+O((\log s)/s)$. Consequently each maximizing index is
$$
 \left\lfloor s+\log s+\gamma+O((\log s)^2/s)\right\rfloor .
$$
The perturbation is inside the floor. The estimates do not determine ties inside the shrinking exceptional windows.
