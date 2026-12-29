# Partial inner maps of order-decreasing transformations

[Problem 7.8 of Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier](https://arxiv.org/pdf/2605.00041v1#page=24) asks for extensions of their full transformation monoid results to families in a number of references. We treat the six order-decreasing families in [Ganyushkin and Mazorchuk, Chapter 14, §14.1, pp. 251–253](https://doi.org/10.1007/978-1-84800-281-4_14), their reference [26].

On $X=\{1,\ldots,n\}$, $n\ge1$, a map is regressive if $f(i)\le i$ at every defined point. Write $F$ for all total regressive transformations and $C$ for those that preserve order. The prefix $P$ allows a partial map, and $I$ means an injective partial map. Thus $PC$ consists of regressive partial maps that preserve order on their domains.

**Results.** The monoids of partial inner maps for $C$, $IF$ and $IC$ are Boolean meet semilattices of orders $2^{n-1}$, $2^n$ and $2^n$. For $F$, $PF$ and $PC$ we give a list without repetitions, a multiplication rule on pairs of partitions and counting formulas. These three cases allow genuine changes of domain. Their essential constraint is the availability of a spare input above each root that is not a block minimum.

## 1. Conventions

Use $gh=g\circ h$ for transformations. Write
$$
D_s=\{a\in M:sa=a=as\},\qquad
\varphi(g,h)\colon D_{gh}\longrightarrow D_{hg},\qquad
a\longmapsto hag.
$$
The inverse swaps $g,h$. In the paper's right-action convention our $\varphi(g,h)$ is their $\varphi(h,g)$, including its domain. The set of generators is unchanged. We multiply **arrows** in application order, so a product $UV$ means first $U$ then $V$. See [§3, including Definition 3.8](https://arxiv.org/pdf/2605.00041v1#page=5) for the generated monoid $\operatorname{Inn}(M)$.

For partial transformations put $Y=\{0\}\cup X$, send undefined points to $0$ and fix $0$. Thus all images, fibres and kernels below refer to the pointed extension. Injectivity is tested only at positive outputs, and order preservation compares only pairs with positive outputs. For total maps use $Y=X$. Write $o=\min Y$.

## 2. A criterion for the semilattice quotient

For a monoid $M$ write $\delta(s)$ for the identity on $D_s$. It equals $\varphi(s,1)$. Call $M$ $\mathcal J$-trivial if mutual two-sided divisibility implies equality.

**Proposition.** Suppose every element of $M$ has a positive idempotent power, as happens for finite monoids. The map $\delta$ is multiplicative if and only if $M$ is $\mathcal J$-trivial. When it is multiplicative it maps onto $\operatorname{Inn}(M)$ and gives the largest semilattice quotient. Its distinct values are indexed by the idempotents, with meet $e\wedge f=(ef)^\omega$.

Here $s^\omega$ denotes the unique idempotent power of $s$. Two idempotent powers agree by passing to a common multiple. In a finite monoid two powers coincide, so a sufficiently large positive multiple of the resulting period gives an idempotent power.

**Proof.** In a $\mathcal J$-trivial monoid, $stx=x$ implies $tx=x$ since $tx$ and $x$ divide each other. Hence $sx=x$ too. Applying this on both sides gives
$$
D_{st}=D_s\cap D_t.
$$
In particular $hag=a$ on $D_{gh}$. Each generator is $\delta(gh)$ and multiplicativity gives surjectivity.

Conversely suppose $\delta$ is multiplicative, and let $a=xby$ and $b=uav$. Thus $a=(xu)a(vy)$. Choose a common positive power $k$ making $e=(xu)^k$ and $f=(vy)^k$ idempotent. Iteration gives $a=eaf$, so $ea=a=af$. Since $e\in D_e=D_x\cap D_u$ and $f\in D_f=D_v\cap D_y$, we have $ue=e$ and $fv=f$. Therefore $b=uav=ueafv=a$.

Finally $\delta(s)=\delta(s^\omega)$. For idempotents $e,f$, equality $D_e=D_f$ implies both $ef=e$ and $ef=f$. This proves the indexing and the product formula. Every homomorphism to a monoid of idempotents takes $s$ and $s^\omega$ to the same value. It therefore factors uniquely through $\delta$. In fact this also proves that its image is commutative, even without that assumption on the target. $\square$

[Denton, Hivert, Schilling and Thiéry, Theorem 3.4](https://arxiv.org/pdf/1010.3455#page=11) already identify the idempotent lattice and its meet. The point here is the criterion for $\delta$ and its relation to $\operatorname{Inn}$. Having only partial identities, as in [the general semilattice criterion](../inner-monoid-classes/README.md), is weaker. In the cyclic group of order two, $\operatorname{Inn}$ consists of the full and empty identities. For the nonidentity element $s$, $\delta(s)^2$ is empty but $\delta(s^2)$ is full.

## 3. Three Boolean cases

On any finite poset, the monoid of monotone deflationary selfmaps satisfies $xay\le a$ pointwise and is therefore $\mathcal J$-trivial. Regression forces $\operatorname{Fix}(fg)=\operatorname{Fix}(f)\cap\operatorname{Fix}(g)$. For an idempotent $e$, $e(p)$ is the greatest fixed point below $p$. Conversely any subset admitting such a greatest element below every $p$ determines an idempotent by this rule. Thus the inner monoid consists of these subsets under intersection. For $C$ on a chain they are precisely the subsets containing $1$. The corresponding domain $D_e$ equals $eMe$.

For $IF$ and $IC$, $D_s$ consists of the maps $a$ whose defined inputs and positive outputs all belong to $\operatorname{Fix}(s)$. Indeed $sa=a$ gives the output condition. At every defined input $i$, $a(s(i))=a(i)>0$ implies $s(i)=i$ by injectivity of $a$. Conversely no other point can be sent into a positive fixed point by $s$, by injectivity of $s$. The two conditions therefore suffice. Since $\operatorname{Fix}(gh)=\operatorname{Fix}(g)\cap\operatorname{Fix}(h)$, both factors act trivially on the relevant inputs and outputs, and $\varphi(g,h)$ is the identity on this domain. Partial identities realize every subset of $X$. Singleton identities distinguish the subsets.

The $\mathcal J$-triviality of $IF$ and $IC$ is also recorded in [Theorem 2.1 and the paragraph preceding it](https://arxiv.org/pdf/2501.00285#page=3), where $IF$ is denoted by $DI$. For $PC$, the large Schröder monoid, compare the right-action $\mathcal R$-triviality result in [Theorem 2.2](https://arxiv.org/pdf/2412.13675#page=3).

## 4. A list for F, PF and PC

A **configuration** consists of a root set $A\subseteq Y$ and a partition of $Y$. Index every block by its minimum $b$, denote the block by $H_b$, write $B$ for the set of minima and write $c(i)$ for the minimum of the block containing $i$. Call a root live if it belongs to $B$. A root designates an available output. A domain map need not fix it.

* Require $B\subseteq A$ and $\max A=\max B$. Necessarily $o\in B$.
* For $F$ or $PF$, each $z\in A\setminus B$ must have a spare point $y>z$ outside $A$.
* For $PC$, each block of positive minimum $b$ lies in the gap from $b$ up to, but excluding, the next root, or through $n$ if there is no next root. Every $z\in A\setminus B$ belongs to $H_0$ and has $z<n$ and $z+1\notin A$.

The domain consists of all maps $a\in M$ with image in $A$ and constant on each block. Equivalently assign to $H_b$ one value $v_b\in A$ with $v_b\le b$. For $PC$ the positive assignments are nondecreasing in $b$, ignoring every zero assignment.

**Theorem.** The elements of $\operatorname{Inn}(M)$ correspond bijectively to ordered pairs of configurations with the same $A$, $B$ and restriction $c|_A$. If $c,d$ are the two index functions, the arrow acts on the indicated domain by $a\mapsto ad$, transferring each $v_b$ unchanged to the new block of minimum $b$. The inverse reverses the pair. In the partial cases $A=B=\{0\}$ gives the identity on the singleton domain consisting of the empty transformation.

### Why the conditions are necessary

Apply a word with generator pairs $(g_i,h_i)$ in order. Let $R$ be their common fixed set. On a generator domain all outputs are fixed by both factors, so $a$ goes to $ag_i$. The image is unchanged, because $ag_i h_i=a$. Put $p_0=1$ and $p_i=g_1\cdots g_i$. By induction the word domain consists exactly of the maps with image in $R$ satisfying
$$
a(p_{i-1}(x))=a(p_{i-1}(g_i h_i(x)))\qquad\text{for all }i,x.
$$
Indeed the current map is $ap_{i-1}$, whose image is that of $a$, and the displayed equation tests the right stabilizer condition.

Generate an equivalence relation from the displayed pairs of arguments. If $x\notin R$, choose the first factor pair moving $x$. The left argument is $x$, and the right one is strictly smaller by regression. Every class minimum therefore belongs to $R$. Each value on $H_b$ is at most $b$, so we may trim $R$ to $A=R\cap[o,\max B]$.

For $F$ and $PF$, if $z\in A$ has no larger point outside $A$, all factors fix every point at or above $z$. No point below $z$ reaches it. The displayed relations isolate $z$, so $z$ is a minimum.

For $PC$, use the gaps beginning at positive points of $R$, together with the initial interval before the first such point. Each factor either stays in the same gap or goes to $0$, by regression and monotonicity relative to the fixed left endpoint. The initial interval cannot cross the first root either. Every displayed relation stays inside a gap or touches $0$. A class of positive minimum therefore lies in one gap, and its minimum must be the root starting the gap. If a retained positive root is not a minimum, it lies in $H_0$. Its gap has size at least two, since a singleton gap admits only trivial relations. Trimming preserves the required conditions.

The index map $c$ itself belongs to the domain. For $PC$, its positive outputs are monotone by the gap property. Thus the intersection of the kernels of the domain maps recovers exactly the partition. Every $z\in A$ is visible by assigning $z$ at the largest minimum and $o$ elsewhere. The union of the images recovers $A$.

Apply the argument also to the inverse word. The two root sets agree by image preservation. The two words act by precomposition by regressive maps $p$ and $q$. The map $p$ sends a target block into a single source block, since agreement for every image $ap$ gives agreement for every $a$ at the corresponding arguments. Similarly $q$ induces the reverse map. The identities $apq=a$ and $a'qp=a'$ on the two domains make these block maps inverse. Both decrease minima weakly and so corresponding minima coincide. All roots are fixed by the word parameters, so the two index functions agree there. This proves necessity and uniqueness, including for the empty word.

### Realizing every pair

For a configuration define a projection $r$ by fixing $A$ and sending each nonroot $i$ to $c(i)$. This is regressive. In $PC$ the nonzero outputs respect order because a positive block stays within its own gap, and the other roots are fixed. For any two such retractions $r,t$ onto $A$ we have $rt=t$ and $tr=r$. The generator $\varphi(t,r)$ takes $D_r$ onto $D_t$ by $a\mapsto at$. Here $D_r$ requires image in $A$ and constancy on the fibres of $r$.

To obtain the desired partition, it remains to require $a(z)=a(c(z))$ at each $z\in A\setminus B$. Choose a spare point $y>z$ outside $A$. For $PC$ use $y=z+1$. Define two retractions $t,u$ fixing $A$, sending $y$ to $z,c(z)$ respectively, and sending every other nonroot to $o$. In $PC$ we have $c(z)=0$, and no intervening root obstructs monotonicity.

Use the word
$$
\varphi(t,r),\quad\varphi(u,1),\quad\varphi(r,t)
$$
in application order. Starting in $D_r$, the middle identity tests whether $at$ belongs to $D_u$. Its image is already in $A$, so the extra test is $at=atu=au$, exactly the desired equality. If successful it leaves the transferred map in $D_t$, and the last generator returns it to $a$. Intersect all these tests with the identity on $D_r$. Different tests may reuse the same spare point.

For a second configuration with the same parameters on $A$, let $r'$ be its projection. Apply the domain identity just constructed, followed by the transfer $\varphi(r',r)$. The result is $ad$ because $r'(i)=d(i)$ off $A$ and $a(i)=a(c(i))=a(d(i))$ on $A$. This proves realization. $\square$

### Why partial monotonicity matters

In $PF_3$ take $A=\{0,1,2\}$ and $c=(0,0,2,2)$ on $0,1,2,3$. The spare point $3$ permits the equality at $1$. The domain maps on $1,2,3$ are $(0,v,v)$ with $v=0,1,2$. All preserve order on their defined inputs. Nevertheless the domain cannot occur in $PC_3$. The observable values $1,2$ force both roots to be fixed throughout a defining word, isolating $1$ in a singleton gap. Thus simply restricting the $PF$ graph lists to monotone inputs would give too many domains.

## 5. Multiplication

Take $(A,c,d)$ followed by $(A',e,f)$. Join the two middle partitions, that is, generate the equivalence relation from all $i\sim d(i)$ and $i\sim e(i)$. Let $k$ be the minimum map of this equivalence. The product is
$$
\boxed{\bigl((A\cap A')\cap[o,\max k(Y)],\ k\circ c,\ k\circ f\bigr).}
$$

The possible intermediate maps are exactly the maps in $M$ with image in $A\cap A'$ constant on the joined blocks. Each new minimum $b$ was already a minimum in both original middle partitions and hence also in each outer partition. In $PC$, any joined block of positive minimum avoids both old zero classes. Each edge within it respects the cuts at the common roots. Consequently the block stays on one side of every such cut, and its minimum is the greatest common root below each of its points. Thus $k$ belongs to $M$, as it plainly does in the other two cases.

The map $k$ separates the middle blocks. Each common root at most $\max k(Y)$ is observable by an assignment to the last block alone, and no larger value is possible. If the intermediate map is $y$, the source and target are $yc$ and $yf$. Their kernels, intersected over the possible $y$, are those of $k\circ c$ and $k\circ f$. Each resulting block has the indicated minimum because both outer maps fix all joined minima. The classification now gives the formula.

For example, in $F_3$ the arrow from $(1,2,1)$ to $(1,2,2)$ with roots $\{1,2\}$ takes the first projection to the second and fixes the constant $1$ map. In its square the join collapses all points, so even the common root $2$ is trimmed away.

## 6. Counts

Group configurations by $(A,B,c|_A)$ and sum the squares of the group sizes. For $F$ and $PF$, put $d_B(i)=|\{b\in B:b\le i\}|$. For each pair $B\subseteq A\subseteq Y$ containing $o$, with equal maxima and the spare point property, the contribution to the order of the inner monoid is
$$
\prod_{z\in A\setminus B}d_B(z)\ \prod_{y\in Y\setminus A}d_B(y)^2.
$$
The other roots choose their block once, the nonroots independently at the two ends. Each minimum is forced to label itself. For domains alone, replace the exponent $2$ by $1$. Shifting the pointed chain identifies $PF_n$ with $F_{n+1}$.

For $PC$ let $x$ count the positive points. A positive live root begins a gap of length $j\ge1$ whose $j-1$ other positions each choose between its live block and the zero block, independently at each end. This gives $L=x/(1-4x)$. Each other positive root begins a gap of length at least two with every point in the zero block, giving $T=x^2/(1-x)$. A nonempty sequence of positive-root gaps must end in a live gap. Including the arbitrary initial interval and the empty chain gives the ordinary generating function
$$
\frac{1}{1-x}\left(1+\frac{L}{1-L-T}\right).
$$
Replace $4$ by $2$ for the domain count.

| $n$ | $F$ | $PF$ | $PC$ | $C$ | $IF$ | $IC$ |
|---|--:|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 | 1 | 2 | 2 |
| 2 | 2 | 7 | 7 | 2 | 4 | 4 |
| 3 | 7 | 42 | 33 | 4 | 8 | 8 |
| 4 | 42 | 335 | 165 | 8 | 16 | 16 |

[The finite checker](verify_regressive.py) compares the graph lists point by point against closure under the defining generators through order four. It also checks the formulas and every product through order three, and the Boolean products through order four.

## 7. Scope

The [earlier chain classification](PROOF.md) covers the order-preserving total, partial and injective partial families $O,PO,IO$ (also written $POI$ for the last one), as well as the ambient partial transformation monoid. Together these results cover the nine order-related families in reference [26], §14.1. Problem 7.8 ranges over additional semigroups and references. The [general submonoid presentation](../transformation-submonoids/README.md) applies abstractly here. The configurations give explicit realizability conditions, canonical data and multiplication without searching through words.
