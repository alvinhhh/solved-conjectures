# Certifying the transition with finite walks

One comparison graph gives a bound on the attained minimum and a structural restriction on **every** minimizer. The test uses a finite number of powers of a rational matrix.

Let $F$ be a connected simple $7$-regular graph of order $N>0$. Set $2m=21N$. Write
$$
 P=\frac12 I+\frac1{14}A_F,\qquad
 V_k=\sum_{j=0}^{k-1}P^j,\qquad
 D_k(x,y)=\sum_z|P^k(x,z)-P^k(y,z)|.
$$
In particular $D_k$ is **twice** the total variation distance. Suppose $0\le\varepsilon\le1/25$ and for one integer $k\ge0$ the following tests hold:
$$
 \begin{aligned}
 D_k(x,y)&\le\varepsilon &&\text{for all }x,y,\\
 V_k(y,y)-V_k(x,y)&\le 12/5+\varepsilon &&\text{for all }x,y,\\
 V_k(v,v)-V_k(u,v)&\ge 2-\varepsilon &&\text{for every oriented edge }uv .
 \end{aligned}                                                    \tag{1}
$$
For the last two it suffices to check $|V_k(y,y)-12/5|\le\varepsilon/2$ and $V_k(u,v)\le2/5+\varepsilon/2$ on the diagonal and on edges, respectively.

For a connected simple graph let its peak be the largest directed expected hitting time for the **ordinary** simple random walk, counting a hit at time zero. Let $M$ be the minimum peak among connected simple graphs with $8N$ vertices and $m$ edges. Then the minimum is attained and
$$
 M\le U:=\frac{104}5N+\frac{117}8\varepsilon N .                    \tag{2}
$$
The comparison graph is obtained from $F$ by replacing each edge with a path of three edges.

If $m\ge12\,000\,000$ and $\varepsilon\le1/74$, put $L=7+128(\lfloor\log_2(2m+1)\rfloor+1)$. Then
$$
 M\ge\frac{104}{105}(2m-2)-L .
$$
Every graph at this size with peak at most $U$, in particular each minimizer, is the three-edge subdivision of a connected simple $7$-regular graph $K$ of order $N$. For every cyclic nonbacktracking walk of positive length $h$ in $K$,
$$
 \frac N{6^h}\le 4+2\varepsilon N+L/7.                               \tag{3}
$$
Here $K$ can differ from $F$.

## Proof

Write $J(x,y)$ for the ordinary hitting times in $F$. For $f=J(\cdot,y)$ the first-step equations at all vertices, including the target by summation, give $Pf=f-\tfrac12+\tfrac N2\mathbf1_y$. Telescoping $k$ steps and subtracting the equation at $y$ gives the exact identity
$$
 J(x,y)=\frac N2(V_k(y,y)-V_k(x,y))+(P^k f)(x)-(P^k f)(y).
$$
If $B$ is the largest $J$, subtract $B/2$ from $f$ in the last difference. Its absolute value is at most $\varepsilon B/2$. Consequently $B\le6N/5+\varepsilon(N+B)/2$, which first gives $B\le5N/4$. Substituting back gives
$$
 J(x,y)\le6N/5+9\varepsilon N/8,\qquad
 J(u,v)\ge N-9\varepsilon N/8\quad(u\sim v).
$$

For clarity the [exact subdivision formulas](SUBDIVISION.md) require no regularity. For a connected simple kernel, let $m$ count edges **after** subdivision. On each path $u,p(u,v),p(v,u),v$, a branch start $x$ has hitting times
$$
 H(x,y)=9J(x,y)\quad(y\text{ a branch}),\qquad
 H(x,p(u,v))=6J(x,u)+3J(x,v)+4m/3-2-2(J(u,v)+J(v,u)).
$$
Indeed for any target $t$, the unnormalized graph Laplacian of $H(\cdot,t)$ equals the degree function minus $2m\mathbf1_t$. Solving the two internal equations gives
$$
 H(p(u,v),t)=\frac{2H(u,t)+H(v,t)}3+2
 -\frac{4m}3\mathbf1_{t=p(u,v)}-\frac{2m}3\mathbf1_{t=p(v,u)} .
$$
Substitute at each branch. For a branch target $y$ the resulting kernel Laplacian is $9\deg_F-6m\mathbf1_y$. For target $p(u,v)$ it is $9\deg_F-4m\mathbf1_u-2m\mathbf1_v$. Since the kernel volume is $2m/3$, the claimed branch formulas have these Laplacians. Connectivity determines them up to a constant, fixed by setting the hitting time at the target to zero.

An internal start adds at most two to the bound for branch starts. If adjacent commute times are at least $C$, the resulting peak is at most
$$
 \max\{9B+2,\ 9B+4m/3-2C\}.
$$
For our degree-seven kernel use $C=2N-9\varepsilon N/4$ and $2m=21N$. This gives (2). For fixed order and size the possible peaks form a finite set by relabeling vertices into a fixed finite range. The construction makes that set nonempty.

At $\varepsilon\le1/74$ we have $U<2m+1$. Apply the [finite lower bound and cycle inequality](FINITE.md) to any graph of peak $W\le U$ in the stated size range. These give the required subdivision, $W\ge104(2m-2)/105-L\ge20N$ using $L+58\le m/2000$, and
$$
 \frac5{13}(W/6^h-58)\le\frac{105}{104}(W+L)-(2m-2).
$$
Insert $20N$ on the left and $U$ on the right to get (3).

## A finite example

Take two copies of $\mathbb Z/113\mathbb Z$. Join $x$ in the first copy to $x+s$ in the second whenever $s^7=1$ modulo 113. The [integer check](check_certificate.py) verifies connectivity, degree seven and (1) for $k=32$ and $\varepsilon=1/100$. Translations and the simultaneous interchange of sides and negation of labels act transitively. Hence one row and symmetry suffice for the potential bounds. The row distance is at most twice the distance of a single row from uniform, using the same unhalved norm. All entries of $P^k$ and $V_k$ can be compared after multiplication by $14^k$.

The comparison graph has 1,808 vertices and 2,373 edges, with peak at most $4733.8525<4747=2m+1$. This example illustrates (2) and falls below the size hypothesis of (3). The script also checks the first-step equations for all ordered subdivision pairs of 45 kernels, including irregular examples, and the finite Green identity with its terminal error on two small regular graphs.

## Formal scope

In the namespace WalkExtrema.Graph, Mix7 states (1) and Mix7.from_visits supplies the sufficient tests. Seven.finite_green, Seven.green_error, ThreeSubdivision.hit_branch, ThreeSubdivision.hit_port and ThreeSubdivision.transfer_bound give the identities and estimates. Mix7.minimum proves (2), certified_structure proves the assertion for any sufficiently good competitor, and certified_minimum combines the bounds for an attained minimum and all its minimizers. The witness-to-minimum statements assume encodable vertex labels, which can always be arranged for finite graphs. The numeric example is a separate exact computation.

For the asymptotic application the [logarithmic-error construction](LOGERROR.md) supplies (1) with $\varepsilon=O(\log N/N)$ for every sufficiently large even $N$. In that argument take $k=T+1$. Its uncentered visit estimates give the two sufficient tests, and the spectral estimate gives $D_k(x,y)\le 2\sqrt N\,\rho^k$ by Cauchy–Schwarz. Choose the constant in $T$ sufficiently large. Thus (2) and (3) give the stated logarithmic error and girth lower bound. The construction of this family remains a written argument.
