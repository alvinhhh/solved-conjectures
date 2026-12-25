# Voter-interval approval ballots

[Question and verification](README.md) · [Candidate intervals](CI.md)

**Theorem.** Deciding whether a supplied committee belongs to the core is coNP-complete on approval profiles in which the supporters of each candidate form an interval of voters. The voter order can be supplied, every candidate can have a supporter, and the number of voters per seat can be integral.

We use the discrete core of [Pierczyński and Skowron](https://arxiv.org/pdf/2108.01987#page=4). A voter strictly prefers a proposal of size at most the committee size if and only if it contains more of that voter's approved names. When $n=kq$, a nonempty proposal $T$ blocks exactly when it has at least $q|T|$ strict supporters. This implies $|T|\le k$ and gives a polynomial certificate of nonmembership.

## 1. An exact interval objective without a size constraint

We use the construction of Alimi, Mömke, Popa and Ruderer in [Section 6.1](https://arxiv.org/pdf/2611.04889#page=12), [Lemma 12](https://arxiv.org/pdf/2611.04889#page=13) and [Appendix B.3](https://arxiv.org/pdf/2611.04889#page=20). It gives a proper family of intervals with distinct endpoints, and ordered points away from the endpoints. For selected intervals $S$, let $c_S(x)$ count those covering $x$. Each point has an exact target $z_x$ and weight $\lambda_x$. Put

$$
\psi_x(d)=\lambda_x\mathbf 1_{d=z_x},\qquad
\Psi(S)=\sum_x\psi_x(c_S(x)).
$$

For clarity, the following consequence of their construction is essential. It is NP-hard to decide whether $\Psi(S)\ge G$ for some subset $S$ **with no size restriction**, with polynomially bounded data and $G>\Psi(\varnothing)$. Discard the origin from the terminal set if present, since it needs no connecting arc. In their directed grid let $e$ count the arcs, $g$ the guards and $\Lambda=e+1$ the weight of each guard. For a rectilinear Steiner arborescence length bound $0\le L\le e$, use $G=\Lambda g+e-L$. There are $e$ unit probes. Missing any guard gives at most $\Lambda(g-1)+e<G$, regardless of the size of $S$. Passing every guard forces exactly the prescribed number of intervals at every stage center. Each interval covers exactly one center, and the targets at these centers sum to $K$ (Appendix B.3, Claim 1). Thus passing all guards forces $|S|=K$. By Lemma 12 the best score at this size is $\Lambda g+e$ minus the minimum arborescence length. With at least one terminal distinct from the origin, the empty selection fails a positive center target. This proves the consequence. Trivial length bounds and empty terminal sets may be decided directly.

## 2. Canceling the price of each interval

Add a point of zero exact reward in each gap between consecutive endpoints. Use [Lemma 13 and the transformation in Section 6.2](https://arxiv.org/pdf/2611.04889#page=14) of the same paper. The lemma gives positive polynomially bounded integer masses $\omega_x$ with common sum $C$ on every interval, computable in polynomial time. Take $D=\Lambda+1$ and $q=DC$. For a point lying in $b_x$ intervals define

$$
F_x(d)=D\omega_x d+\psi_x(d)-\psi_x(0),\qquad 0\le d\le b_x .
$$

Use **all** levels through $b_x$, even when $b_x>K$. The increments are positive integers because the largest possible decrease in exact reward is $\Lambda$. For every subset of intervals, double counting gives

$$
\sum_x F_x(c_S(x))=q|S|+\Psi(S)-\Psi(\varnothing). \tag{1}
$$

A point with $b_x=0$ contributes zero to (1). Write $\Delta=G-\Psi(\varnothing)>0$ and $A=\lceil\Delta/q\rceil$.

## 3. Ballots and the supplied committee

Each original interval becomes a distinct candidate outside the committee. In order of points $x$, and then of levels $1\le d\le b_x$, create a block of $F_x(d)-F_x(d-1)$ voters. Each voter in this block approves the following names.

* All the interval candidates covering $x$.
* The same $A$ common members of the committee, shared by all blocks.
* Exactly $d-1$ further committee members private to this block. Each such name is approved by the entire block.

Append a bonus block of $q+qA-\Delta$ voters, approving the common members and one new bonus candidate outside the committee. This block has at least $q$ voters. Let $n_0$ count the voters so far, $k_0$ the committee members so far, and $m_0$ the number of original intervals. Set

$$
k=1+\max\{k_0,\ A+1+m_0,\ \lfloor n_0/q\rfloor\}.
$$

Add $k-k_0$ new committee members and append $kq-n_0$ voters approving precisely these new members. Nobody else approves them. These last voters cannot improve. All voter and candidate counts are polynomially bounded. Each candidate's approvers are consecutive, including the common candidates whose interval ends at the bonus block. Every interval candidate has some approvers since it carries positive mass and all the relevant increments are positive.

## 4. Why reusing committee members cannot create a false block

Any block needs more than $A$ names. Every voter who can improve already has at least $A$ approved members. If a common member is missing, exchanging any selected noncommon name for it preserves every strict supporter. Repeat until all $A$ common members are present. Delete any members approved only by the final padding voters.

Consider a selected member private to a block $(x,d)$. If an unselected interval covers $x$, replace the member by that interval. This preserves the count in the block and decreases no other relevant count. Otherwise all $b_x$ intervals covering $x$ are present. Delete the private member, since the block still has at least $d$ interval candidates and hence still strictly improves. Each operation preserves affordability. Iterating removes every such private member.

Finally include the bonus candidate if it is absent. This adds at least $q$ supporters at cost $q$, and the resulting size is at most $A+1+m_0\le k$. We have therefore reduced any block to the common members, the bonus candidate and a set $S$ of original intervals.

For this proposal block $(x,d)$ supports exactly when $c_S(x)\ge d$. Telescoping its multiplicities over the levels, then applying (1), gives the number of strict supporters minus the required number as

$$
\sum_x F_x(c_S(x)) +q+qA-\Delta-q(A+1+|S|)
=\Psi(S)-G .
$$

Thus a block exists if and only if some subset has $\Psi(S)\ge G$. In particular the common and bonus candidates alone fall short by $\Delta$. This proves the theorem.
