# One primary step in an idempotent centralizer

Use right actions and left-to-right products. We allow distinct nonempty sets $X,Y$ with idempotents $e,d$, respectively. Write $R=Xe$, $S=Yd$, $X_r=e^{-1}(r)$ and $Y_s=d^{-1}(s)$. Points of $R,S$ are called roots. Let $a:X\to X$ commute with $e$ and $b:Y\to Y$ commute with $d$. We seek maps $u:X\to Y$, $v:Y\to X$ satisfying
$$
                    eu=ud,\qquad dv=ve,\qquad uv=a,\qquad vu=b.      \tag{1}
$$
For $(Y,d)=(X,e)$ this is precisely a single primary swap in the centralizer. We use choice for arbitrary sets.

## The test

Set $A=Xa$, $B=Yb$, $M=A\cup R$, $N=B\cup S$. Write $M_r=M\cap X_r$, $N_s=N\cap Y_s$. The first test uses only the images and roots. Try a pair of maps
$$
 g:M\to N,\qquad h:N\to M,\qquad
 eg=gd,\quad dh=he,\quad gh=a|_M,\quad hg=b|_N.                      \tag{2}
$$
Such a pair intertwines the respective restrictions, since $ag=ghg=gb$ on $M$ and similarly $bh=ha$ on $N$.

For $s\in S$ define the set of missing values
$$
 D_s=\left(\bigcup_{r\in R:\,rg=s} X_r a\right)\setminus N_s h .
$$
For every $s\in S$ and $z\in N$, require
$$
       |\{t\in D_s:tg=z\}|
          \ \le\ |\{y\in Y_s\setminus N:yb=z\}|.                     \tag{3}
$$
Do the symmetric test as well. Put
$$
 C_r=\left(\bigcup_{s\in S:\,sh=r} Y_s b\right)\setminus M_r g .
$$
For every $r\in R$ and $t\in M$, require
$$
       |\{z\in C_r:zh=t\}|
          \ \le\ |\{x\in X_r\setminus M:xa=t\}|.                     \tag{4}
$$
These are cardinalities of actual sets. In particular no subtraction of infinite cardinals is intended. One counts a demand only once in a given fibre, however many source roots or points make it.

**Theorem.** A pair (1) exists if and only if some pair (2) passes (3) and (4). More precisely these tests characterize which pairs (2) extend.

**Necessity.** If (1) holds then $au=ub$, $bv=va$, so $Au\subseteq B$ and $Bv\subseteq A$. Roots go to roots. Restricting gives (2). For $t\in D_s$ choose $x\in X_r$ with $xa=t$ and $rg=s$. Then $y=xu\in Y_s$ satisfies $yv=t$, hence $y\notin N$. Also $yb=(yv)u=tg$. Distinct $t$ require distinct $y$, proving (3). Interchange the roles to obtain (4).

**Sufficiency.** For each $s$ assign distinct $y_{s,t}\in Y_s\setminus N$ to $t\in D_s$ with $y_{s,t}b=tg$, possible by (3) since the candidate sets for different $z$ are disjoint. Prescribe
$$
                           y_{s,t}v=t .
$$
This respects the roots. If $t=xa$ with $xe=r$ and $rg=s$, then $te=ra=rgh=sh$. Also $(y_{s,t}v)g=y_{s,t}b$. By (4) symmetrically assign distinct $x_{r,z}\in X_r\setminus M$ for $z\in C_r$ and set $x_{r,z}u=z$, so $zh=x_{r,z}a$ and $zd=rg$.

These assignments do not interfere. Each reserved point maps into the opposite core, where the reverse map was fixed in (2). For any remaining $x\in X_r\setminus M$, put $s=rg$, $t=xa$. If $t\in N_s h$ choose $xu$ in $N_s$ with that $h$-value. Otherwise put $xu=y_{s,t}$. Either choice gives $xuv=xa$. Make the reverse choices on all remaining $y\in Y_s\setminus N$ in exactly the same way using $M_{sh}$ and the reserved $x_{sh,z}$. Neither side uses a point whose reverse value is still undecided. This proves all four equations.

Only the counts of outside points by their root and their next value, together with the two cores carrying both maps, are needed. The usual one-image quotient test for unconstrained maps in [transformation lags](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/PROOF.md) does not by itself impose these fibre requirements.

## Forgetting the fibres changes the answer

Let $X=Y$ have roots $r,s$ and fibres $\{r,x,t,y\}$, $\{s,w\}$. Both maps fix both roots. Define
$$
\begin{array}{c|rrrrrr}
 &r&s&x&t&y&w\\ \hline
 a&r&s&x&r&t&s\\
 b&r&s&r&r&r&w\\
 u&r&s&w&r&y&s\\
 v&r&s&r&r&t&x
\end{array}
$$
The last two rows give $uv=a,vu=b$ in the full transformation monoid. Both $a$ and $b$ commute with the idempotent projecting to the two roots. The cores satisfy (2), for example $g(r,s,x,t)=(s,r,w,s)$ and $h(s,r,w)=(r,s,x)$, listing values in the indicated order.

But in any pair (2), the fixed points of $a,b$ correspond bijectively under $g,h$ because the products act as identities there. Roots match roots, so $xg=w$ and hence $rg=s$. Now $t\in X_r a$ is not fixed by $a$, while all of $N$ is fixed by $b$ and therefore $N h$ consists of fixed points of $a$. Thus $t\in D_s$. The fibre $Y_s=\{s,w\}$ has no outside point. Inequality (3) fails. The core test alone and the unconstrained primary test can both pass while no primary swap exists in the centralizer.

## Counting ordered witnesses on finite sets

Fix (2). Sum over subsets $L\subseteq X\setminus M$ and $K\subseteq Y\setminus N$, intended to be the outside points **hit** by $v,u$, respectively. Prescribe $xu$ for each $x\in L$ as a point of $N_{(xe)g}$ with $(xu)h=xa$. Prescribe $yv$ for $y\in K$ as a point of $M_{(yd)h}$ with $(yv)g=yb$. Sum over all such prescriptions. They are necessary because $x=yv$ implies $xu=yb\in B$, and $y=xu$ implies $yv=xa\in A$.

Write $h^+$ for $h$ enlarged by the prescriptions on $K$. For each $s\in S$, $t\in M$, let
$$
\begin{aligned}
 n_{s,t}&=|\{x\in X\setminus(M\cup L):(xe)g=s,\ xa=t\}|,\\
 c_{s,t}&=|\{y\in N_s:yh=t\}|,\\
 k_{s,t}&=|\{y\in K:yd=s,\ yh^+=t\}|.
\end{aligned}
$$
The remaining $u$-values for this group are a function on $n_{s,t}$ points with $c_{s,t}$ optional and $k_{s,t}$ compulsory targets. By inclusion-exclusion its count is
$$
 P(n,c,k)=\sum_{j=0}^k(-1)^j\binom{k}{j}(c+k-j)^n,\qquad 0^0=1 .
$$
Multiply over $s,t$. Multiply also by the reverse product, interchanging $(X,e,R,M,a,g,L)$ with $(Y,d,S,N,b,h,K)$. These choices are independent because each chosen target has its reverse value already prescribed, and every compulsory point must be hit by a remaining argument, since the cores and the prescribed points map into the opposite core. The requirement that every point of $K,L$ is hit makes the decomposition unique. Summing the products over the indicated data and over (2) gives the exact number of ordered pairs (1).
