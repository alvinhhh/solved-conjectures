# Which associativity conditions can be omitted?

[Problem and scope](README.md) · [Lean theorem](../../lean/SVAnswer.lean) · [Finite checks](verify.py)

Let $A$ be a normal subloop of a loop $Q$. Write $u/v$ for the unique $z$ with $zv=u$, and use the associator
$$
[a,x,u]=\bigl(((ax)u)/(xu)\bigr)/a .
$$
For $a,b\in A$ and $x,u,v\in Q$, the six clauses in [Stanovský and Vojtěchovský, (A3)](https://arxiv.org/pdf/1509.05733v1#page=10) are as follows.

| Clause | Requirement |
| --- | --- |
| i | Every inner mapping of $Q$ restricts to an automorphism of $A$. |
| ii | $ab=ba$ |
| iii | $(ab)x=a(bx)$ |
| iv | $(ax)b=a(xb)$ |
| v | $(xa)b=x(ab)$ |
| vi | $[a,x,u]=[a,x,v]$ whenever $u/v\in A$ |

**Theorem.** Each of the lists (i, ii, iii, vi) and (i, ii, v, vi) is equivalent to (A3). Even retaining iv does not allow both iii and v to be omitted. Lean proves these assertions. The additional examples in the last section show that each four-clause list is irredundant.

## Exchanging iii and v

As noted in the paper, vi implies iv. Set $u=b$ and $v=1$ to obtain $[a,x,b]=[a,x,1]=1$.

Fix $x$. The inner mapping $T(a)=(xa)/x$ satisfies $T(a)x=xa$. By i it acts bijectively and multiplicatively on $A$. Clause iv gives
$$
(xa)b=(T(a)x)b=T(a)(xb)=T(a)(T(b)x).
$$
The other side of v is
$$
x(ab)=T(ab)x=(T(a)T(b))x.
$$
Thus v at $a,b,x$ is precisely iii at $T(a),T(b),x$. As $a,b$ vary, these pairs run through $A^2$. This proves both directions. Only iv and the stated properties of $T$ enter the exchange.

The implication allowing v to be omitted is also implicit in the authors' proof of Theorem 4.1. Their passage from (A3) to (A4) uses iii both directly and through Lemma 2.2(i) and does not require v. The calculation above gives the reverse exchange directly.

## An eight-element obstruction to dropping both clauses

Take $A=\mathbb Z/4$ and a disjoint copy $\{x_c:c\in A\}$. Write $\oplus$ for bitwise exclusive or on the two-bit representatives. Define a multiplication $W$ by
$$
ab=a+b,\qquad ax_c=x_ca=x_{a\oplus c},\qquad x_cx_d=c+d.
$$
Each translation permutes the two layers and maps each layer bijectively onto its destination. The identity is $0$, and the layer map is a homomorphism onto $\mathbb Z/2$ with kernel $A$. In particular $A$ is normal.

The loop is commutative. For iv the only case to check outside $A$ reduces to associativity of $\oplus$. On each layer every translation acts on the subscripts by $z\mapsto c\pm z$, since $c\oplus z=c+(-1)^c z$ modulo four. These maps are closed under composition and inversion. Any translation word fixing the identity preserves $A$ and has zero constant term there. Its restriction to $A$ is therefore an automorphism, proving i.

For vi, compute $((ax)u)/(xu)$ before the final division by $a$.

| $x$ | $u\in A$ | $u=x_d$ |
| --- | --- | --- |
| $b\in A$ | $a$ | $(a+b)\oplus b$ |
| $x_c$ | $a$ | $(a\oplus c)-c$ |

The result depends on $u$ only through its layer. This proves vi since $u/v\in A$ exactly when the layers agree. But
$$
(1\cdot1)x_0=x_2,\qquad 1\cdot(1\cdot x_0)=x_0,
$$
where $1$ is the residue class modulo four. This violates iii and, by commutativity, v.

## The other three clauses

For completeness, the following examples establish the remaining irredundance statements. They supplement the [formal theorem](../../lean/SVAnswer.lean).

Keep the two layers and $ab=a+b$. Now use $ax_c=x_ca=x_{a+c}$. Then ii–v hold because a triple with at most one element outside $A$ uses only addition on the subscripts. Both of the following rules for the remaining products are Latin, so they again give loops with normal kernel $A$.

* **Clause i.** In $U$ set $x_cx_d=\pi(c)+d$, where $\pi$ interchanges 2 and 3 and fixes 0 and 1. For vi the associator is zero unless $x=x_c$ and $u=x_d$, when it is $\pi(a+c)-\pi(c)-a$, independent of $d$. Right translation by $x_0$ twice fixes zero and acts as $\pi$ on $A$. This is not an automorphism since $\pi(1+1)=3$.
* **Clause vi.** In $V$ set $x_cx_d=c\oplus d$. The layerwise argument for i in $W$ still applies. Now $[1,x_0,x_0]=0$ and $[1,x_0,x_1]=2$, although $x_0/x_1\in A$.
* **Clause ii.** Take $Q=A=S_3$. Associativity gives iii–vi and inner mappings are automorphisms. Two distinct transpositions do not commute.

The example $U$ uses a cyclic kernel deliberately. For a normal Klein four subloop, every permutation of the subloop fixing zero is an automorphism, so i cannot fail there.
