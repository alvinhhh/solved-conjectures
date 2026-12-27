# Extreme delays caused by one extra arrival in an M/G/1 queue

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

How often does one extra arrival cause extreme delays under both first-come-first-served (FCFS) and preemptive-resume last-come-first-served (LCFS-PR)? The [proof and source discussion](PROOF.md) address [Jacobovic, Levering and Boxma, §§6.1.3–6.1.4](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=21) for stable queues with a finite mean and a regularly varying service tail of index $-\nu$.

* [Fixed initial state and service](joint.md). A single large future busy period contributes to both costs at the same location. For positive added service the proof gives the joint tail measure, including its mass on the FCFS axis.
* [Stationary FCFS](stationary.md). The initial workload dominates for $1<\nu<2$ and the added service dominates for $\nu>2$. The equivalent retains both terms at $\nu=2$. At the integrable endpoint $\nu=1$ the tail is slowly varying.
* [Random initial state and service](stationary-joint.md). With a shared residual list independent of the tag and future input, the proof gives simultaneous exceedance constants when the list length has a moment of order $p>\nu$. This includes the stationary LCFS-PR list.

## Verification

[ExternalityKernel](../../lean/ExternalityKernel.lean) covers the two finite jump identities and the FCFS weight integral. [ExternalityTime](../../lean/ExternalityTime.lean) covers a truncated moment bound and an integral estimate for a deviation probability kernel. The queue coupling, probabilistic hypotheses, busy-period tails and final asymptotics are proved in writing. See [formal scope](FORMAL.md).

From the project's `lean` directory, run the project checker with both roots.

```sh
lake env python3 -B check.py ExternalityKernel ExternalityTime
```

From `results/queue-externalities`, run the [exact checks](verify.py) with Python 3.13.

```sh
python3.13 -IB verify.py
python3.13 -IBO verify.py
```

Each run compares the complete output of [the coefficient calculations](check.py) and [the queue and integral checks](traces.py) with the saved [coefficients](results.md) and [traces](traces.md). The examples test finite identities and constants.
