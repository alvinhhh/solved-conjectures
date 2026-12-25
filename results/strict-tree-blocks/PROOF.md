# Two components, one state and strictly alternating blocks

**Theorem.** There is a single two-component distributed bottom-up tree automaton with one state whose language is nonrecognizable in strict exact-$k$ mode for **every** $k\ge1$. The same holds for strict positive at-most-$k$ mode. The languages may depend on the mode and on $k$.

This refutes Conjecture 1 of K. Krithivasan and A. Ramanujan, [*On the Power of Distributed Bottom-up Tree Automata*, FCS 2011, PDF p. 6](https://worldcomp-proceedings.com/proc/p2011/FCS2998.pdf#page=6). Here recognizable means accepted by an ordinary finite bottom-up tree automaton. See also A. Ramanujan, [*Blackboards on Trees*, §1, p. 3](https://arxiv.org/pdf/2612.32231v1#page=3) on the distinction between the original conjecture and a version with a different switching convention. We address Conjecture 1 in the original model.

## 1. Conventions

In the [FCS paper, Definitions 1 and 6, pp. 3–4](https://worldcomp-proceedings.com/proc/p2011/FCS2998.pdf#page=3), a component replaces a node whose children have already received states by an output state. A leaf needs no children. The system may start with either applicable component. In exact-$k$ mode control passes to a **different** component after each block of $k$ steps if processing continues. The block ending at acceptance also has length $k$. A switch is not a rule application.

Component state sets can overlap. In particular [Theorem 6, p. 5](https://worldcomp-proceedings.com/proc/p2011/FCS2998.pdf#page=5) takes both equal to the same state set. We do this with a singleton. We include no state-to-state rules, which makes their step-counting convention immaterial. A state may occur at multiple active positions. In the at-most statement we explicitly require between $1$ and $k$ steps per block, as in [Ramanujan, §3](https://arxiv.org/pdf/2612.32231v1#page=7) with strict switching imposed. Inserting empty blocks could defeat the switch requirement.

## 2. The machine

The alphabet has two constants $a_0,b_0$, two unary letters $a,b$ and a binary $f$. The only state $q$ is final. The complete rule sets are

| Component | Rules |
|---|---|
| $A$ | $a_0\to q$, $a(q)\to q$, $f(q,q)\to q$ |
| $B$ | $b_0\to q$, $b(q)\to q$ |

For $r,s\ge1$ write

$$
U_r=a^{r-1}(a_0),\qquad V_s=b^{s-1}(b_0),\qquad T(r,s)=f(U_r,V_s).
$$

We only test the machine on these forks. It can also accept trees of other shapes.

**An obstruction.** Any complete computation on $T(r,s)$ must use $A$ exactly $r+1$ times and $B$ exactly $s$ times. Every rule consumes one node, and its label fixes the component. Distinct $A$ blocks must be separated by nonempty $B$ blocks. Hence in either mode acceptance implies

$$
r+1\le k(s+1). \tag{1}
$$

This applies to every permissible interleaving, including one starting on the right.

**An infinite family of successes.** For each $n\ge1$ put $r_n=(n+1)k-1$ and $s_n=nk$. Run

$$
(A^k B^k)^n A^k .
$$

The first $2n$ blocks process $nk$ nodes bottom-up on each branch. The last block processes the remaining $k-1$ left nodes and the root. When $k=1$ this last block consists of just the root. This computation works in both modes.

## 3. Finite-state substitution

Fix $k$ and either mode. If an ordinary nondeterministic bottom-up machine with finite state set $Q$ accepted the same language, assign to $U_{r_n}$ the subset of $Q$ attainable at its root. There are at most $2^{|Q|}$ profiles. Infinitely many indices have the same profile. Take two such indices $n,m$ with $m>nk$.

The machine accepts $T(r_n,s_n)$. On replacing the left child by $U_{r_m}$ it can still supply exactly the state used at that child, so it must accept $T(r_m,s_n)$. But

$$
r_m+1=(m+1)k>k(nk+1)=k(s_n+1),
$$

contradicting (1). This proves the theorem. The proof uses only the behavior on the displayed inputs and requires no deterministic-machine assumption.

## 4. Scope and relation to earlier work

The FCS paper uses branch substitution in Example 2, obtains nonrecognizability with three components in the exact-mode construction of Example 5 and Theorem 3, and gives an at-most example in Theorem 5. Its Theorem 6 gives the reverse inclusion for exact one. Our point is that a strict switch alone bounds the work on either branch in terms of work on the other. Giving the root to $A$ and shortening its branch by one permits complete final blocks for every $k$ with just two components.

For the node-consuming model in [Problem 6.4, p. 24](https://arxiv.org/pdf/2612.32231v1#page=24), impose different consecutive components while retaining positive blocks. The three collapse questions then have the following answers.

* **Exact one and at most $k$.** Both strictly contain the recognizable languages. To realize any ordinary machine, duplicate its rules in both components as in FCS Theorem 6. Alternate components at every node of a bottom-up evaluation. Conversely, forgetting the components of this duplicated machine recovers an ordinary evaluation. The theorem above gives strictness.
* **At least one.** This still gives precisely the recognizable languages, as does unrestricted mode. Take the union of the rule sets for an ordinary machine. For the converse correspondence choose a component supplying each step and group each maximal constant run into a block. Every such block is nonempty and consecutive ones have different components.

The second bullet is a written observation. In particular, nonrecognizability in exact-$k$ mode does not exclude an equivalent strict exact-one machine. This argument does not decide the original Conjecture 2.

### The synchronized example under strict switching

There is also a short adjustment of [Ramanujan’s Theorem 5.3, pp. 16–19](https://arxiv.org/pdf/2612.32231v1#page=16) for $k\ge2$. This concerns the node-consuming model only. The original construction has $k$ chains, a joining symbol $f$ and $k-1$ successive unary wrappers. Each chain starts in component $A$ at the leaf and alternates components up the chain. A chain state records its index and level parity. The $f$ rules require the $k$ tops to have common parity. The wrappers are available in both components.

In the displayed machine $D_k$ the final $k$ steps must be $f$ and the wrappers. In strict exact-$k$ mode this is a whole block. The immediately preceding step is a chain top, which uses the very same component as $f$. Thus this particular machine has no accepting strict exact-$k$ computation.

Move each of the two $f$ rules to the opposite component, leaving all other rules in place. The underlying ordinary machine is unchanged. In either strict exact-$k$ or strict at-least-$k$ mode, $f$ and the wrappers must be in one block since the wrappers alone are too few to form a block. The immediately preceding chain top now uses the opposite component, so the last block contains exactly those $k$ steps. Each earlier block contains at most one step on each chain by alternation along that chain. It needs at least $k$ steps and hence advances every chain exactly once. All lengths agree. Conversely, equal lengths allow one block per level followed by the final block, now with a legal switch. This gives the same synchronized language in both modes. This modification is a written consequence of the paper’s construction and is separate from the one-state proof. We make no claim here to classify all inclusions between different block sizes.
