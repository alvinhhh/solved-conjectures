# Which words occur in fixed-priority chip-firing?

[Huang and Tian, §4, p. 10](https://arxiv.org/pdf/2610.08949#page=10) · [Exact checks](verify.py)

Let $D$ be a finite strongly connected directed multigraph with at least two vertices. Write $a_{uv}$ for the arc counts, $d_v=\sum_j a_{vj}$ for outdegrees, $\lambda_v=d_v-a_{vv}>0$ and $\Delta=A-\operatorname{diag}(d)$. Loops count towards the threshold $d_v$ but firing $v$ decreases its own pile by only $\lambda_v$. Each step fires the first legal vertex in a fixed total order $\prec$, adding the corresponding row of $\Delta$. If none is legal the configuration stays fixed. A legal vertex has at least its threshold in chips. All initial piles are nonnegative integers.

Let $\rho$ be the positive primitive integer row with $\rho\Delta=0$, and $\ell=\sum_v\rho_v$. [Huang and Tian, Theorem 4.1](https://arxiv.org/pdf/2610.08949#page=8) shows that a least-period active word has content $\rho$. We give a cyclic criterion in terms of the word alone. It also determines every initial configuration realizing it and all compatible priority orders. We then bound the transient, including the sharp leading constant as the chip total increases.

## 1. A cyclic test

Here is a direct prefix version which also works without being given $\rho$. For a proposed word of length $n>1$ let $h_v(t)$ be the total change at $v$ from the first $t$ letters. Require $h(n)=0$ and $h(t)\ne0$ for $0<t<n$, testing vector equality. At every cut $0\le t<n$ and every vertex $v\prec w_t$ require
$$
h_v(t)<d_v,\qquad h_v(t)<h_v(s)\quad\text{for all }0\le s<n\text{ with }w_s=v .
$$
This is necessary and sufficient. Indeed legality of the prescribed letters and nonnegativity of the initial piles force each initial pile to be at least
$$
L_v=\max\bigl(\{0\}\cup\{d_v-h_v(s):0\le s<n,\ w_s=v\}\bigr).
$$
Earlier vertices must be illegal, so these least piles must satisfy $L_v+h_v(t)<d_v$ for $v\prec w_t$. Expanding the maximum gives the test. Conversely, starting with $L$ forces every prescribed firing. Each legal firing preserves nonnegativity, and the return and nonreturn tests give least period $n$. A larger nonnegative start works exactly when all the earlier-vertex inequalities persist. Testing the rotations gives the answer for cyclic words. This is the form proved in [ChipCriterion](../../lean/ChipCriterion.lean).

### A graph of forced comparisons

Consider any word $w=w_0\cdots w_{\ell-1}$ with content $\rho$. At the cut immediately before letter $t$ define the prefix change
$$
h_v(t)=\sum_{0\le i<t}\Delta_{w_i v},\qquad
m_v=\min_{0\le t<\ell}h_v(t),\qquad e_v(t)=h_v(t)-m_v .
$$
Since $h(\ell)=h(0)=0$, $e_v(t)$ is the largest net gain of chips at $v$ over any cyclic segment ending at that cut, including the empty segment. In particular it is independent of the cut chosen as the start.

**Criterion.** Form a directed graph on the vertices of $D$. For every $t$ add
$$
w_t\longrightarrow v\qquad(v\ne w_t,\ e_v(t)\ge\lambda_v).
$$
The word occurs if and only if every arrow points forward in the priority order. In particular the word can be realized with some order precisely when this graph is acyclic, and all such orders are its topological sorts.

More precisely, all realizing starts for the given rooted word and order are
$$
c_v=a_{vv}-m_v+r_v,\qquad r_v\in\mathbb Z_{\ge0},
\qquad r_v+e_v(t)<\lambda_v\quad\text{whenever }v\prec w_t.
$$

**Proof.** Each coordinate's minimum is attained immediately after one of its own firings. Indeed, it only decreases when that vertex fires, and every vertex occurs. If a minimum is attained during a constant stretch, follow that stretch backwards cyclically. Immediately after any legal firing of $v$ there are at least $a_{vv}$ chips there. Thus every realizing start has $r_v\ge0$ as stated. At cut $t$ its pile at $v$ is $a_{vv}+e_v(t)+r_v$, giving precisely the displayed strict inequalities for earlier vertices.

Conversely, the indicated piles are all nonnegative. At the selected vertex $w_t$ the next prefix change in that coordinate is $-\lambda_{w_t}$, so $e_{w_t}(t)\ge\lambda_{w_t}$. The prescribed vertex is legal and every earlier one is illegal. The steps are therefore forced and return to the start. An earlier return would have nonempty content in the integral left kernel, hence a positive multiple of $\rho$, which is too long. Finally the choice $r=0$ works whenever any choice works, giving the arrow criterion. ∎

For example, on the bidirected triangle, with priority $1\prec2\prec3$, the words $123$ and $132$ both pass. The minimum starts are $(2,1,0)$ and $(2,0,1)$. Higher totals can always be achieved by adding chips at vertex 3.

## 2. Exact counts by word

For a passing word let $C=\sum_v(a_{vv}-m_v)$ and let $s$ be the last vertex in priority order. For $v\ne s$ put
$$
k_v=\lambda_v-\max_{t:v\prec w_t}e_v(t).
$$
These are positive integers. The generating function by chip total for the number of distinct active orbits with this cyclic word is
$$
\frac{z^C}{1-z}\prod_{v\ne s}(1+z+\cdots+z^{k_v-1}).
$$
Indeed $r_s$ is unrestricted and $0\le r_v<k_v$ otherwise. No nontrivial rotation fixes the word, since a repeated shorter word would contradict primitivity of the content. Each orbit therefore has exactly one state with the chosen rooted word. A cyclic shift changes the minimum start by a row sum of firing updates, preserving $C$.

## 3. The time to reach a cycle or a stable configuration

We give an explicit bound for every start and an asymptotic formula for the worst start. The argument uses standard sink stabilization and the order of the sink-addition element, as in [Farrell and Levine, §§2.1–2.2](https://arxiv.org/pdf/1502.04690#page=5). Details are included since the dynamics here use a fixed priority and no permanent sink.

Use row vectors for configurations. Put $S=V\setminus\{s\}$, $M=-\Delta_{SS}$, $b=(a_{sv})_{v\in S}$, $p=\rho_s$ and $\eta=\rho_S$. Then $\eta M=pb$. The inverse of $M$ exists and is nonnegative. Indeed $M=\operatorname{diag}(d_S)(I-P)$ where $P$ is the matrix of transition probabilities inside $S$ for the walk choosing an outgoing arc uniformly. From every vertex there is a positive chance of hitting $s$ within $|V|$ steps. Thus some power has maximum row sum strictly less than one, and $\sum_{j\ge0}P^j=(I-P)^{-1}$. Define the positive column $g=M^{-1}\mathbf1$ and positive row $q=bM^{-1}=\eta/p$.

Let $x$ be the initial off-$s$ piles and $u=(d_v-1)_{v\in S}$. Set
$$
K=\max\left(0,\left\lceil\max_{v\in S}
\frac{((u-x)M^{-1})_v}{q_v}\right\rceil\right),
\qquad T=K+p .
$$
Then the number of steps before reaching a fixed state or an active periodic orbit is at most
$$
\boxed{T+(x+Tb)g.}
$$

**Proof.** First regard $s$ as a sink. Each off-$s$ firing decreases the current off-$s$ row times $g$ by exactly one. Hence stabilization terminates. The firing count row for stabilization of a nonnegative row $y$ is the componentwise least nonnegative integral $f$ with $y-fM\le u$. In fact, if a legal sequence were about to exceed any such $f$ for the first time at $v$, the firing count at $v$ already equals $f_v$ and all other counts are at most their bounds. The pile there is at most $(y-fM)_v<d_v$, a contradiction. This argument needs no lower bound on the final row of the comparison script.

For any integral $y$ there is a greatest integral row $a(y)$, with either sign allowed, for which
$$y+a(y)M\le u.$$
To see existence, subtract a sufficiently large multiple of $(\det M)\mathbf1^{\mathsf T}M^{-1}$, taking the determinant in absolute value. This is an integral row and its product with $M$ is a positive constant row. Feasible rows are bounded above by $(u-y)M^{-1}$ and are closed under coordinatewise maximum, since off-diagonal entries of $M$ are nonpositive. Taking a maximizer for each coordinate and then their maximum gives the claim. Define $Y(y)=y+a(y)M$. It is nonnegative. If $Y_v(y)<a_{vv}$, increasing $a(y)_v$ by one would still satisfy the upper bounds, a contradiction. Also $Y(y+zM)=Y(y)$ for every integral row $z$ by translation. When $y\ge0$ and $a(y)\le0$, the least-action argument gives $Y(y)$ as the ordinary stabilization.

In the actual process, $s$ can fire only after all other vertices stabilize. Just before testing $s$ after $t$ previous firings of $s$, the off-$s$ row is the stabilization of $x+tb$ whenever that test is reached. Indeed, one may move the additions to $S$ to the start. All original off-$s$ firings then stay legal and their final row stays the same. The remaining chips are at $s$. For $t\ge K$ we have
$$
a(x+tb)\le (u-x)M^{-1}-tq\le0.
$$
The stabilized row is thus $Y(x+tb)$ and repeats with period $p$ since $pb=\eta M$. If the test at $T$ is reached, the whole configuration there equals that at $K$. Otherwise there was a stable stop earlier. By the potential $g$ the number of off-$s$ firings up to any of these tests is at most $(x+Tb)g$. This proves the bound. ∎

For a fixed graph and order, let $\tau(N)$ be the largest transient over starts with total $N$. Then
$$
\boxed{\tau(N)=N\max_{v\ne s} g_v+O_D(1).}
$$
Indeed, $K$ is bounded by its value for $x=0$, giving the upper bound. Put all $N$ chips at a maximizing vertex. Stabilizing before the first test of $s$ takes at least $N\max_v g_v-ug$ steps. For $N>\sum_v(d_v-1)$ a stable stop is impossible. On an active orbit $s$ fires within $\ell$ steps, so at most $\ell$ of these initial steps could already be periodic. This gives the matching lower bound.

## 4. Counts without listing words

Let $G=\mathbb Z^S/\mathbb Z^S M$. The map $Y$ selects a unique stable representative as defined above for each class. Translation by $b$ has order $p$ in $G$, since $t b M^{-1}=t\eta/p$ is integral precisely when $p$ divides $t$, by primitivity. For each orbit $\mathcal C$ of this translation, one active orbit occurs at total $N$ exactly when
$$
N\ge d_s+\max_{[y]\in\mathcal C}\sum_{v\in S} Y(y)_v.
$$
Indeed stabilizing $Y(y)+b$ gives $Y(y+b)$, because $a(Y(y))=0$ and feasibility can only shrink after addition of $b\ge0$. Under the displayed condition, the vertex $s$ can fire at every test and all intervening firings are forced. Conversely, repeat any active orbit until the bound $K$ has been reached. Its test states have exactly the displayed representatives along the translation orbit. Different translation orbits have disjoint test states, and each cycle contains such a state.

In particular, for $N>\sum_v(d_v-1)$ the number of cycles is $|\det M|/p$. Equating the two counts gives the identity
$$
\sum_{[w]\ {\rm passing}}\ \prod_{v\ne s} k_v(w)
=\frac{|\det M|}{\rho_s}
$$
over cyclic words. The right side is the classical graph invariant given by the greatest common divisor of the directed spanning tree counts, by the matrix-tree theorem and the primitive period vector relation. The word weights on the left can be read entirely from the prefix changes.
