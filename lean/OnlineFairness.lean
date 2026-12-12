import ClusterStrategy
import ClusterSchedules

/-! A single online policy works against every stream of individual updates. -/
noncomputable section
namespace MovingCenters

open Finset
variable {X : Type*} [DecidableEq X] {D : Dist X} {M : Set X} {k : ℕ}

theorem winning_rule (hk : 0 < k) (seed : ∃ C, Legal M k C) (hmin : ZeroAttained D M) :
    Nonempty (WinningRule D M k) := by
  obtain ⟨F⟩ := online_fixed hk seed hmin
  by_cases h : 12 ≤ k
  · obtain ⟨O⟩ := online_omissions D h
    obtain ⟨P⟩ := online_plan F O
    exact online_switch h P
  · exact online_small hk (by omega) F

/-- The rule sees the previous population and committee, then the new population.
The next committee cannot depend on a later input. -/
structure Policy (X : Type*) where
  initial : Finset X → Finset X
  next : Finset X → Finset X → Finset X → Finset X

def Policy.run (P : Policy X) (N : ℕ → Finset X) : ℕ → Finset X
  | 0 => P.initial (N 0)
  | t+1 => P.next (N t) (P.run N t) (N (t+1))

/-- The only exception for the empty population is that a tested group must
be nonempty. At positive populations this follows from the quota itself. -/
def Proportional (D : Dist X) (M : Set X) (k : ℕ) (N C : Finset X) : Prop :=
  ∀ S : Finset X, S ⊆ N → S.Nonempty → quota N.card k ≤ S.card →
    ∀ y ∈ M, ∃ i ∈ S, ∃ c ∈ C, D.d i c ≤ 190 * D.d i y

private theorem WinningRule.proportional (W : WinningRule D M k) {N C : Finset X}
    (h : W.live N C) : Proportional D M k N C := by
  intro S hS hne hq y hy
  have hcover := (W.valid h).2 {y} (by simpa)
  have hf := hcover.fair (show 0 < liveQuota N.card k by unfold liveQuota; omega)
  rw [show (189 : ℝ)+1 = 190 by norm_num] at hf
  exact hf y (mem_singleton_self y) S hS (max_le (card_pos.mpr hne) hq)

/-- A strategy is fixed before any stream is quantified. A repeated population
can be ignored, including an attempted insertion of an existing identity. -/
def Successful (D : Dist X) (M : Set X) (k : ℕ) (P : Policy X) : Prop :=
  ∀ N : ℕ → Finset X, (∀ t, N t = N (t+1) ∨ Change (N t) (N (t+1))) →
    ∀ t, Legal M k (P.run N t) ∧ Proportional D M k (N t) (P.run N t) ∧
      Cost (P.run N t) (P.run N (t+1)) ≤ 15 ∧
      (N t = N (t+1) → P.run N t = P.run N (t+1))

theorem WinningRule.policy (W : WinningRule D M k) : ∃ P, Successful D M k P := by
  classical
  have select : ∀ N C E, ∃ C', (N = E → C = C') ∧
      (W.live N C → (N = E ∨ Change N E) → W.live E C' ∧ Cost C C' ≤ 15) := by
    intro N C E
    by_cases he : N = E
    · subst E
      exact ⟨C, fun _ => rfl, fun h _ => ⟨h, by simp [Cost]⟩⟩
    by_cases h : W.live N C ∧ Change N E
    · obtain ⟨C', live, cost⟩ := W.move h.1 h.2
      exact ⟨C', fun e => (he e).elim, fun _ _ => ⟨live, cost⟩⟩
    exact ⟨C, fun _ => rfl, fun hl hu => (h ⟨hl, hu.resolve_left he⟩).elim⟩
  let P : Policy X :=
    ⟨fun N => Classical.choose (W.start N), fun N C E => Classical.choose (select N C E)⟩
  refine ⟨P, ?_⟩
  intro N hstep
  have move (t : ℕ) (live : W.live (N t) (P.run N t)) :
      W.live (N (t+1)) (P.run N (t+1)) ∧ Cost (P.run N t) (P.run N (t+1)) ≤ 15 := by
    rw [Policy.run]
    exact (Classical.choose_spec (select (N t) (P.run N t) (N (t+1)))).2 live (hstep t)
  have invariant : ∀ t, W.live (N t) (P.run N t) := by
    intro t
    induction t with
    | zero => exact Classical.choose_spec (W.start (N 0))
    | succ t ih => exact (move t ih).1
  intro t
  have h := invariant t
  refine ⟨(W.valid h).1, W.proportional h, (move t h).2, ?_⟩
  rw [Policy.run]
  exact (Classical.choose_spec (select (N t) (P.run N t) (N (t+1)))).1

/-- Exact eligibility for every insertion/deletion stream, including arbitrary
initial populations. The feasible set may be infinite. -/
theorem exact_dynamic_clustering (hk : 0 < k) (seed : ∃ C, Legal M k C)
    (hmin : ZeroAttained D M) : ∃ P, Successful D M k P := by
  obtain ⟨W⟩ := winning_rule hk seed hmin
  exact W.policy

/-- On finite candidate sets the only size requirements are 1 ≤ k ≤ |M|. -/
theorem finite_dynamic_clustering (D : Dist X) (M : Finset X) (hk : 0 < k) (hm : k ≤ M.card) :
    ∃ P, Successful D (↑M : Set X) k P := by
  obtain ⟨C, hc, he⟩ := exists_subset_card_eq hm
  exact exact_dynamic_clustering hk ⟨C, he, fun _ hi => hc hi⟩
    (finite_attains D M (card_pos.mp (hk.trans_le hm))).zero

/-- A successful rule at a positive committee size is possible precisely when
there are enough sites and every distance-zero infimum is attained. -/
theorem dynamic_criterion (hk : 0 < k) :
    (∃ P, Successful D M k P) ↔ (∃ C, Legal M k C) ∧ ZeroAttained D M := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨_, (hP (fun _ => ∅) (fun _ => Or.inl rfl) 0).1⟩, singleton_necessity ?_⟩
    intro x
    let N : ℕ → Finset X := fun _ => {x}
    obtain ⟨hc, hf, _⟩ := hP N (fun _ => Or.inl rfl) 0
    have hn : (P.run N 0).Nonempty := card_pos.mp (by rw [hc.1]; exact hk)
    refine ⟨P.run N 0, hn, hc.2, 190, by norm_num, ?_⟩
    intro y hy
    have hq : quota (N 0).card k ≤ ({x} : Finset X).card := by
      change quota ({x} : Finset X).card k ≤ _
      rw [card_singleton, quota, show 1 + k - 1 = k by omega, Nat.div_self hk]
    obtain ⟨i, hi, c, hc', hdist⟩ := hf {x} (Subset.refl _) (singleton_nonempty _) hq y hy
    rw [mem_singleton.mp hi] at hdist
    exact ⟨c, hc', hdist⟩
  · rintro ⟨seed, hzero⟩
    exact exact_dynamic_clustering hk seed hzero

#print axioms winning_rule
#print axioms WinningRule.policy
#print axioms exact_dynamic_clustering
#print axioms finite_dynamic_clustering
#print axioms dynamic_criterion

end MovingCenters
end
