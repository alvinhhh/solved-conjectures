import ChainSweepTree
import ChainSweepDeficit
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config
variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] {F : Config k V}
variable {X : Finset V} {h : ℕ} {c : Fin k → Bool}

/-- Group all leaves by their chosen extended permutation. Each group is
independently ordered at every fork, since its direction may depend on its color. -/
theorem Tree.group (t : F.Tree h X) (law : F.SelectorCriterion) (hc : F.Proper X c) :
    ∃ table : (Fin k → Fin k) → List (Entry k V),
      (∀ σ, F.Run X c σ (table σ)) ∧ (∑ σ, (table σ).length) = 2 ^ h := by
  classical
  induction t with
  | @leaf X bad =>
    obtain ⟨σ, Y, hy, cyc, mono, neg⟩ := obstruction law bad c
    let a := fun τ : Fin k → Fin k => if τ = σ then [Y] else []
    refine ⟨a, ?_, ?_⟩
    · intro τ
      by_cases ht : τ = σ
      · subst τ
        simp only [a, ite_true]
        refine ⟨?_, by simp⟩
        intro Z hZ
        have : Z = Y := List.mem_singleton.mp hZ
        subst Z
        exact ⟨by simp [hy], cyc, mono, neg⟩
      · simp [a, ht, Run]
    · rw [Finset.sum_eq_single σ]
      · simp [a]
      · intro τ _ hτ
        simp [a, hτ]
      · simp
  | fork hu hw a _ _ ihl ihr =>
    obtain ⟨l, hl, lenl⟩ := ihl (hc.shrink hu)
    obtain ⟨r, hr, lenr⟩ := ihr (hc.shrink hw)
    have join := fun σ => (hl σ).join (hr σ) hu hw a hc
    let table := fun σ => (join σ).choose
    have spec := fun σ => (join σ).choose_spec
    refine ⟨table, fun σ => (spec σ).1, ?_⟩
    have lengths : ∀ σ, (table σ).length = (l σ).length + (r σ).length :=
      fun σ => (spec σ).2
    simp only [lengths, Finset.sum_add_distrib, lenl, lenr, pow_succ, Nat.mul_two]

theorem Tree.capacity (t : F.Tree h X) (law : F.SelectorCriterion) (hc : F.Proper X c) :
    2 ^ h ≤ k ^ k * k := by
  obtain ⟨table, groups, count⟩ := t.group law hc
  rw [← count]
  calc
    _ ≤ ∑ _σ : Fin k → Fin k, k := by
      apply Finset.sum_le_sum
      intro σ _
      by_cases hnil : table σ = []
      · simp [hnil]
      obtain ⟨Y, hY⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hnil)
      have run := groups σ
      have hs := (run.1 Y hY).2.1
      have lt := no_repeat hs (table σ) (fun Z hZ => (run.1 Z hZ).2.2.2) run.2
      exact lt.le.trans (card_finset_fin_le _)
    _ = k ^ k * k := by
      rw [Finset.sum_const_nat (m := k) (fun _ _ => rfl), Finset.card_univ,
        Fintype.card_pi_const, Fintype.card_fin]

omit [NeZero k] in
theorem enough_leaves (hk : 2 ≤ k) : k ^ k * k < 2 ^ (k ^ 2) := by
  have h₁ : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
  have h₂ : k ≤ 2 ^ (k - 1) := by omega
  have h₃ : (k - 1) * (k + 1) < k ^ 2 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, pow_two]
    have : 0 < k * k := Nat.mul_pos (by omega) (by omega)
    omega
  rw [← pow_succ]
  exact (Nat.pow_le_pow_left h₂ (k + 1)).trans_lt
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) h₃)

/-- The forbidden height, without assuming any common support across a subtree. -/
theorem no_tall_tree (law : F.SelectorCriterion) (hk : 2 ≤ k) (X : Finset V) :
    ¬ F.Tree (k ^ 2 + k.choose 2) X := by
  rw [Nat.add_comm]
  intro t
  obtain ⟨Y, _, sub, c, hc⟩ := t.bipartite (F.edges_card X)
  exact (enough_leaves hk).not_ge (sub.capacity law hc)

end ChainSweep.Config

#print axioms ChainSweep.Config.Tree.group
#print axioms ChainSweep.Config.Tree.capacity
#print axioms ChainSweep.Config.no_tall_tree
