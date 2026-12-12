# Why every optimum gives the same utilities

[Question and sources](README.md) · [Lean proof](../../lean/CappedUtilities.lean) · [Exact examples](verify.py)

## The program and the answer

Fix finite sets of participants and projects. Participant $i$ has a real budget $B_i>0$. Project $j$ has a funding cap $C_j>0$, possibly infinite. Use Kroer and Peters’ [normalization for Program (16)](https://arxiv.org/pdf/2503.16414v3#page=25). Each value $v_{ij}$ is either zero or strictly greater than one. Keep these values fixed when comparing optima.

A feasible contribution matrix $b$ has nonnegative entries, with $b_{ij}=0$ whenever $v_{ij}=0$. Its row sums are at most $B_i$ and its project totals $x_j=\sum_i b_{ij}$ are at most $C_j$. The objective and utilities are

$$
F(b)=\sum_{i,j:\,b_{ij}>0} b_{ij}\log\frac{v_{ij}x_j}{b_{ij}},
\qquad u_i(b)=\sum_j v_{ij}x_j.
$$

A zero contribution gives a zero summand, including when the whole column is zero. An infinite cap can be replaced by $1+\sum_i B_i$ without changing the feasible matrices, since $b_{ij}\le B_i$. This observation concerns the program itself.

**Theorem.** If $b$ and $c$ maximize $F$ over these matrices, then $u_i(b)=u_i(c)$ for every $i$.

We prove the implication directly. The existence of a maximum also follows by compactness. The zero matrix is feasible, every entry is bounded by its row budget, and the constraints are closed. Continuity follows by writing the contribution of a column as

$$
\sum_{i:\,v_{ij}>0} b_{ij}\log v_{ij}-\sum_i H(b_{ij})+H(x_j),
\qquad H(t)=t\log t,\quad H(0)=0.
$$

## 1. A project keeps its contribution shares

Let $m=(b+c)/2$. Denote the project totals of $b,c,m$ by $x_j,y_j,z_j$, respectively. The midpoint is feasible. For each $z_j>0$ put $p_{ij}=m_{ij}/z_j$. We claim that $m$ is optimal and

$$
b_{ij}=x_jp_{ij},\qquad c_{ij}=y_jp_{ij}.
\tag{1}
$$

To see this, take one column of $b$ with total $x>0$ and denote its entries by $a_i$. Write $p_i$ for the midpoint shares. The excess

$$
D(a)=\sum_{i:\,a_i>0} a_i\log\frac{a_i}{xp_i}
$$

is nonnegative. Indeed, $a_i>0$ implies $p_i>0$, and $\log t\le t-1$ at $t=xp_i/a_i$ gives a lower bound $a_i-xp_i$ for each summand. At $a_i=0$ the contribution is zero and the same lower bound holds. The bounds sum to zero, with equality exactly when $a_i=xp_i$ for every $i$. For a zero column set $D(a)=0$. The equality condition is then automatic.

For each column with $z_j>0$, add the excesses for $b$ and $c$. Summing over columns gives $2F(m)-F(b)-F(c)$, since the linear valuation terms cancel and $b_{ij}+c_{ij}=2m_{ij}$. Columns with $z_j=0$ vanish at both endpoints. Optimality of the endpoints makes this sum nonpositive. Every excess is therefore zero and $m$ is optimal. This proves (1), including when only one endpoint funds a project.

In particular, whenever $x_j=y_j$ the entire column of payments agrees.

## 2. A bound for changing one contribution

At a feasible point, consider an entry $a$ with value $v>0$ in a column of total $X>0$. Change only that entry to $a+t>0$ and suppose $X+t>0$. The change in the objective is at least

$$
t\log\frac{vX}{a+t}.
\tag{2}
$$

Indeed, the exact change is $t\log v+H(X+t)-H(X)-H(a+t)+H(a)$. Apply the tangent inequality for $H$ at $X$ to the term $H(X+t)$ and at $a+t$ to $H(a)$. The bound $H(q)\ge H(p)+(q-p)(1+\log p)$ for $p>0,q\ge0$ follows from $\log(p/q)\le p/q-1$ for $q>0$ and directly for $q=0$. Substitution gives (2). This argument permits negative $t$ and also permits a previously zero payment to become positive.

## 3. An exchange rate for each participant

Work at an optimum. Suppose $i$ values project $j$ and $0<X_j<C_j$. Write $a$ for the contribution of $i$ to $j$ and $R=v_{ij}X_j$. Since $v_{ij}>1$, we have $R>X_j\ge a$.

First, $i$ spends the full budget. Otherwise we can increase $a$ by a positive $t$ smaller than the budget slack, the project slack and $R-a$. Formula (2) gives a strictly positive gain.

Now consider any project $k$ receiving a payment $d>0$ from $i$, and put $S=v_{ik}X_k>0$. We claim

$$
R d\le S a.
\tag{3}
$$

This is equality when $k=j$. Otherwise, if $Rd>Sa$, choose

$$
0<t<\min\left\{C_j-X_j,\ d,\ \frac{Rd-Sa}{R+S}\right\}.
$$

Move $t$ from $k$ to $j$. This is feasible, and applying (2) to the two distinct columns gives total gain at least

$$
t\log\frac{R(d-t)}{S(a+t)}>0,
$$

a contradiction. Because $B_i>0$ and the row is exhausted, there is at least one such positive payment $d$. Inequality (3) forces $a>0$. Applying (3) in both directions between any two valued projects strictly between their funding bounds shows that $v_{ij}X_j/a$ is the same for both.

## 4. Sum the payment differences

At the midpoint every project whose total changes satisfies $0<z_j<C_j$. Fix $i$. If $i$ values no changed project, the claim is immediate. Otherwise, by Section 3, the midpoint row spends $B_i$. Both endpoint rows spend at most $B_i$, so their average can equal $B_i$ only if both spend exactly $B_i$.

On all changed projects that $i$ values, the positive ratio

$$
r_i=\frac{v_{ij}z_j}{m_{ij}}=\frac{v_{ij}}{p_{ij}}
$$

is independent of $j$. Therefore (1) gives

$$
v_{ij}(x_j-y_j)=r_i(b_{ij}-c_{ij}).
$$

This identity holds on every remaining project as well. An unchanged project has identical payments by Section 1. A project with zero value to $i$ receives zero from $i$ at both endpoints. Summing over $j$ gives $u_i(b)-u_i(c)=r_i(B_i-B_i)=0$, as claimed.

## Exact examples and the role of scaling

Take two participants with budgets $(2,2)$, three projects with caps $(1,3,3)$, and valuation rows $(4,2,2)$ and $(6,3,3)$. Let both participants pay $(1/2,1/2,1)$ in the first solution and $(1/2,1,1/2)$ in the second. The project totals are respectively $(1,1,2)$ and $(1,2,1)$. Both utility vectors are $(10,15)$.

Here is an independent optimality certificate used by [the checker](verify.py). For finite caps, choose $r_i,s_j\ge1$ with $\sum_i v_{ij}/r_i\le s_j$ for every $j$. Then every feasible matrix satisfies

$$
F(b)\le\sum_i B_i\log r_i+\sum_j C_j\log s_j.
$$

For a funded column put $q_i=b_{ij}/x_j$. After subtracting the row and column log multipliers, the residual per unit of funding is

$$
\sum_{i:\,q_i>0}q_i\log\frac{v_{ij}}{r_i s_j q_i}
\le \sum_{i:\,q_i>0}\frac{v_{ij}}{r_i s_j}-1\le0.
$$

The first inequality uses $\log t\le t-1$. Summing and using feasibility proves the bound. In the example choose $r=(4,6)$ and $s=(2,1,1)$. Each funded column has shares $q_i=v_{ij}/(r_i s_j)$ and each constraint with multiplier greater than one is tight, proving optimality. The checker tests these conditions using rational arithmetic and also factors rational log arguments into primes to compare the objective and the bound exactly.

Strict scaling matters. With one participant, two projects, unit budget and caps, and both valuations equal to one, every feasible point has objective zero. Contributions $(0,0)$ and $(1,0)$ give different utilities. This instance falls outside the required normalization.
