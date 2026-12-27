# When should unstarted jobs go first?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Formal scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Take \(m\ge2\) identical machines and independent jobs with a common two-point distribution on positive integer lengths \(a<b\). A job reveals its length when it has received \(a\) units of service. All jobs are available, the scheduler can preempt and migrate at integer times, and a job can use at most one machine per slot. Each slot serves as many distinct unfinished jobs as possible. The aim is to minimize expected time to finish every job.

[Borst, Bruno, Coffman and Phillips (1997), §4](https://www.cs.columbia.edu/~coffman/webpapers/Two-Atom.pdf#page=12) ask when it is optimal to give the next slot to \(m\) unstarted jobs, whatever other jobs are partly served. Both proposed extensions hold. Put \(k=b-a\).

* For \(a=1\), **\(k(m-1)+1\) unstarted jobs suffice**. This threshold is [sharp uniformly over the short probability](SHARP.md) when \(k\ge2\). For \(k=1\) the least-accrued-time decision is optimal in every state.
* For \(a\ge2\), **\(ak(m-1)+1+3m^2\) unstarted jobs suffice**. This bound applies to every \(m\ge2\). We do not determine the smallest uniform threshold for \(a\ge2\).

One optimal policy makes these decisions at every qualifying state. It may make different choices once fewer jobs remain unstarted.

The [proof](PROOF.md) extends the original two-machine exchange. It then compares actual schedules with a rule allowed to see test results one at a time. A reserve of unstarted jobs makes the same value attainable when the scheduler must commit to a whole slot before receiving any results. The [supplement](EXCESS.md) computes the eventual difference between optimal expected makespan from a fresh start and expected total work rounded up to whole machine slots. The difference is the all-short probability times a polynomial on each residue class. See the [source comparison](REFERENCES.md) for earlier results and priority limits.

## Verification

The argument in the paper is independent of numerical checks. [Three Lean modules](FORMAL.md) check the stopping recursion, the relation between batches and sequential tests, the reserve reduction under its closure hypothesis, and deterministic packing. The scheduling model, exchange argument, relation between state policies and the relaxation, and supplementary cost formulas are proved in writing.

The formal sources are [TurnpikeBands](../../lean/TurnpikeBands.lean), [TurnpikePlan](../../lean/TurnpikePlan.lean) and [TurnpikePacking](../../lean/TurnpikePacking.lean). From the [Lean directory](../../lean/), run `lake env python3 check.py TurnpikePlan TurnpikePacking` after the [repository setup](../../lean/README.md).

From this result directory, with Python 3.10 or later and no external packages, run

```sh
set -e
for f in sharp.py verify.py; do
    python3 -IB "$f"
    python3 -IBO "$f"
done
```

[sharp.py](sharp.py) compares all possible initial numbers of tests and subsets of known jobs in 342 cases. It also checks three instances where serving only fresh jobs one below the threshold loses strictly. [verify.py](verify.py) uses integer-scaled Bellman recursions. Across five parameter choices it evaluates 54,737 unrestricted states, compares 96 initial actions and relaxation values, checks 134 reductions of reserve profiles, and tests 21 instances of the finite formula and 25 coefficient signs.
