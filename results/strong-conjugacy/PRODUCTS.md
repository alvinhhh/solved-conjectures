# When every product lies in a subgroup

[Problem 6.15 of *Four Notions*, arXiv:1503.00915v2, p. 33](https://arxiv.org/pdf/1503.00915v2#page=33) asks for an analogue of Theorem 4.28 in the variety $\mathcal W$. Here is a criterion for each inclusion. They can have different answers even for three elements.

Let $S$ have zero and suppose $S^2=\{ab:a,b\in S\}$ is completely regular, meaning each of its elements lies in a subgroup. This is [the definition of $\mathcal W$](https://arxiv.org/pdf/1503.00915v2#page=17). In particular $a^2$ lies in a subgroup for every $a$. Use [condition (A)](SEPARATION.md) and put
$$
          \tag{B} a\notin S^2\ \Longrightarrow\ a^2=0.
$$
Then
$$
\begin{aligned}
  \sim_c\ \subseteq\ \sim_{tr} &\quad\Longleftrightarrow\quad \text{(A)},\\
  \sim_c\ \subseteq\ \sim_p &\quad\Longleftrightarrow\quad \text{(A) and (B)}.
\end{aligned}
$$
In the second line one may replace containment by equality, or replace $\sim_p$ by $\sim_p^*$. Condition (A) also has a test just on idempotents in this setting. For each $d<f$ there must be a nonzero idempotent $k\le f$ with $kd=0$.

## Passing to the subgroup part

A product in $S^2$ with a zero power is zero, since it belongs to a subgroup. If $xy=0$ then $yx=0$ by squaring, and then $xzy=0$ by squaring again. This is the insertion property of [Lemma 4.31](https://arxiv.org/pdf/1503.00915v2#page=23).

If $a^2=0$ then $a z a=0$ for $z\in S$ and so $(az)^2=(za)^2=0$. Hence $aS=Sa=\{0\}$. A nonzero such $a$ has a singleton c-class, since $ag\ne0$ forces the forward witness $g$ to be an adjoined identity and then $ag=gb$ forces $a=b$. The zero class is also a singleton.

If $a^2\ne0$, let $e=a^\omega$ and $a''=ae=ea$. We have $a''\ne0$ since $(a'')^2=a^2$, and $a''$ is a group element with identity $e$. We claim
$$
                            a\sim_c a'' .
$$
Take $e$ in both directions. The intertwinings are immediate and $e$ fixes every left multiple of $a''$ on the right. If $zae=0$, then $za^3=0$ by multiplying by $a^2$. For $z\in S$, inserting $z$ between successive occurrences of $a$ gives $(za)^3=0$ and therefore $za=0$. For an adjoined identity $z$, the premise contradicts $a''\ne0$. This proves the claim, including the intermediate assertion suggested in Problem 6.15.

## The two criteria

The trace assertion is [the general separation theorem](SEPARATION.md). Its application of (A) can be tested on idempotents alone here. Any witness $xf=x\ne0$ belongs to $S^2$ and so is regular. The construction $k=fyx$ with $xyx=x$ applies.

Suppose $\sim_c\subseteq\sim_p$. Then (A) holds since $\sim_p\subseteq\sim_{tr}$. Every element outside $S^2$ is isolated under primary steps, because a factorization using the adjoined identity can only swap an element with itself. It is therefore isolated under $\sim_p^*$ too. If $a\notin S^2$ and $a^2\ne0$, the claim just proved connects it by $\sim_c$ to $a''\in S^2$, a contradiction. This proves necessity of both conditions even for containment in $\sim_p^*$.

Conversely suppose (A) and (B) hold. Elements outside $S^2$ have singleton c-classes by (B). Inside $S^2$ all elements are regular, so [the regular-pair argument](SEPARATION.md) gives $\sim_c\subseteq\sim_n\subseteq\sim_p$ there. This proves sufficiency.

Finally on $S^2$ trace-conjugate elements are naturally conjugate. Indeed $a a^\omega=a$ and $b b^\omega=b$ there, so the trace witnesses directly meet the natural equations. Thus every primary pair in $S^2$ is c-conjugate, and the other primary pairs are equalities. This proves $\sim_p\subseteq\sim_c$ on $S$ without (A) or (B). In fact $\sim_p=\sim_p^*$ here, since on $S^2$ both coincide with trace conjugacy and points outside are isolated.

## The two inclusions differ

Use [Araújo et al., Example 2.17(2)](https://arxiv.org/pdf/2301.04252v3#page=10), renaming $1$ and $2$ as $e$ and $x$. Take $S=\{0,e,x\}$ with zero absorbing and every product of two nonzero elements equal to $e$. This associative semigroup has $S^2=\{0,e\}$ and belongs to $\mathcal W$. Condition (A) holds since the only proper comparison of idempotents is $0<e$. But $x^2=e\ne0$ violates (B). Indeed $x\sim_c e$ and no primary step can leave $x$. Thus even the equivalence of the first two clauses of Theorem 4.28 cannot be retained throughout $\mathcal W$.
