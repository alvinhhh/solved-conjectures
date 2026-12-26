import GatedHoward

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace GateCycle.Run
open scoped Classical

variable {I A : Type} (r : Run I A)

/-- The periodic states of a proposed policy, whether or not it is accepted. -/
def proposedCore [Fintype I] (p : I → A) : Finset I :=
  Finset.univ.filter fun i => ∃ m : ℕ, 0 < m ∧ (fun j => r.x.dst (p j))^[m] i = i

/-- A Howard proposal locally maximizes the old gain and retains the old action at ties of zero. -/
structure Proposal (t : ℕ) (p : I → A) : Prop where
  legal : ∀ i, r.x.src (p i) = i
  best : ∀ a, r.x.gain t a ≤ r.x.gain t (p (r.x.src a))
  keep : ∀ i, p i ≠ r.policy t i → 0 < r.x.gain t (p i)

/-- The aggregate gate on the full proposal. Unchanged cyclic actions have zero old gain. -/
def passes [Fintype I] [DecidableEq A] (θ : ℝ) (t : ℕ) (p : I → A) : Prop :=
  (∃ i ∈ r.proposedCore p, p i ≠ r.policy t i) →
    θ * r.x.delta t ≤ ∑ a ∈ (r.proposedCore p).image p, r.x.gain t a

/-- No profitable action remains. -/
def stopped (t : ℕ) : Prop := ∀ a, r.x.gain t a ≤ 0

/-- Compare to every feasible stationary policy satisfying its own Bellman equations. -/
def dominates (t : ℕ) : Prop :=
  ∀ (p : I → A) (v : I → ℝ), (∀ i, r.x.src (p i) = i) →
    (∀ i, v i = r.x.reward (p i) + r.x.disc (p i) * v (r.x.dst (p i))) →
    ∀ i, v i ≤ r.x.value t i

variable [Fintype I] [DecidableEq A]

/-- Run the full proposal on a pass and a single global maximizer on a failure.
A finite terminated run may be extended by repeating its last policy. -/
structure Execution (θ : ℝ) : Prop where
  discount : ∀ a, 0 ≤ r.x.disc a ∧ r.x.disc a < 1
  source : ∀ t i, r.x.src (r.policy t i) = i
  bellman : ∀ t i, r.x.gain t (r.policy t i) = 0
  cores : ∀ t, r.core t = r.proposedCore (r.policy t)
  charged : ∀ t, r.x.cycles t = (r.core (t+1)).image (r.policy (t+1))
  ceiling : ∀ t a, r.x.gain t a ≤ r.x.delta t
  maximizer : ∀ t, ∃ a, r.x.gain t a = r.x.delta t
  update : ∀ t, 0 < r.x.delta t → ∃ p, r.Proposal t p ∧
    (r.passes θ t p → r.policy (t+1) = p) ∧
    (¬r.passes θ t p → ∃ i, r.x.gain t (r.policy (t+1) i) = r.x.delta t ∧
      ∀ j, j ≠ i → r.policy (t+1) j = r.policy t j)

variable {r} {θ : ℝ} {t T : ℕ}

theorem optimal_at_stop (h : r.Execution θ) (hs : r.stopped t) : r.dominates t := by
  intro p v hp hv i
  let d := fun j => v j - r.x.value t j
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ d ⟨i, Finset.mem_univ _⟩
  suffices h0 : d j ≤ 0 from sub_nonpos.mp ((hj i (Finset.mem_univ i)).trans h0)
  by_contra hbad
  have pos := lt_of_not_ge hbad
  have h1 := hs (p j)
  unfold Trace.gain at h1
  rw [hp] at h1
  have hd := h.discount (p j)
  have h2 := (mul_le_mul_of_nonneg_left (hj (r.x.dst (p j)) (Finset.mem_univ _)) hd.1).trans_lt
    (mul_lt_of_lt_one_left pos hd.2)
  dsimp only [d] at h2
  linarith only [h1, h2, hv j]

theorem accepted_step (h : r.Execution θ) (hpos : 0 < r.x.delta t) :
    (∀ i, 0 ≤ r.x.gain t (r.policy (t+1) i)) ∧
    (∃ i, r.x.gain t (r.policy (t+1) i) = r.x.delta t) ∧
    ((r.changed t → θ * r.x.delta t ≤ r.x.mass t) ∨
      (∃ i, ∀ j, r.policy (t+1) j ≠ r.policy t j → j = i)) := by
  obtain ⟨p, hp, hy, hn⟩ := h.update t hpos
  by_cases hg : r.passes θ t p
  · have he := hy hg
    refine ⟨?_, ?_, Or.inl ?_⟩
    · intro i
      rw [he]
      by_cases hi : p i = r.policy t i
      · rw [hi, h.bellman]
      · exact (hp.keep i hi).le
    · obtain ⟨a, ha⟩ := h.maximizer t
      refine ⟨r.x.src a, ?_⟩
      rw [he]
      exact le_antisymm (h.ceiling _ _) (ha.symm.le.trans (hp.best a))
    · unfold changed Trace.mass
      rw [h.charged, h.cores (t+1), he]
      exact hg
  · obtain ⟨i, hi, hrest⟩ := hn hg
    refine ⟨?_, ⟨i, hi⟩, Or.inr ⟨i, ?_⟩⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, hi]
        exact hpos.le
      · rw [hrest j hj, h.bellman]
    · intro j hne
      exact Classical.byContradiction fun hj => hne (hrest j hj)

theorem prefix_of_execution (h : r.Execution θ) (hr : ∀ t < T, ¬ r.stopped t) :
    r.Admissible T ∧ r.branches θ T := by
  have hpos : ∀ t < T, 0 < r.x.delta t := by
    intro t ht
    by_contra! hh
    exact hr t ht (fun a => (h.ceiling t a).trans hh)
  have hx := fun u hu => accepted_step h (hpos u hu)
  refine ⟨⟨h.discount, fun t _ => h.source t, fun t _ => h.bellman t,
    fun t ht => (hx t ht).1, hpos, fun t _ => h.ceiling t,
    fun t ht => (hx t ht).2.1, ?_, fun t _ => h.charged t⟩,
    fun t ht => (hx t ht).2.2⟩
  intro u _ i
  rw [h.cores]
  simp only [proposedCore, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

variable [Fintype A] [Nonempty I]

/-- Given integral upper bounds M and L, a stopped policy dominating every stationary
competitor is reached within M + (M+1)(n+m)L updates. No terminal index is assumed. -/
theorem reaches_optimum (h : r.Execution θ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {M L : ℕ} (hM : ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ ≤ (M : ℝ))
    (hL : (Fintype.card I : ℝ)^2 * Real.log ((Fintype.card I : ℝ)^2) < (L : ℝ)) :
    ∃ t ≤ M + (M+1) * ((Fintype.card I + Fintype.card A) * L),
      r.stopped t ∧ r.dominates t := by
  let B := M + (M+1) * ((Fintype.card I + Fintype.card A) * L)
  by_contra hfail
  have hgo : ∀ t < B+1, ¬ r.stopped t := by
    intro u hu hstop
    exact hfail ⟨u, Nat.le_of_lt_succ hu, hstop, optimal_at_stop h hstop⟩
  obtain ⟨ha, hb⟩ := prefix_of_execution h hgo
  obtain ⟨K, hk, ht⟩ := branch_bound ha hθ hθ' hb hL
  have hkm : K ≤ M := Nat.cast_le.mp (hk.trans hM)
  exact Nat.not_succ_le_self B (ht.trans (Nat.add_le_add hkm
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hkm 1))))

end GateCycle.Run

end

#print axioms GateCycle.Run.proposedCore
#print axioms GateCycle.Run.Proposal
#print axioms GateCycle.Run.passes
#print axioms GateCycle.Run.stopped
#print axioms GateCycle.Run.dominates
#print axioms GateCycle.Run.Execution
#print axioms GateCycle.Run.optimal_at_stop
#print axioms GateCycle.Run.accepted_step
#print axioms GateCycle.Run.prefix_of_execution
#print axioms GateCycle.Run.reaches_optimum
