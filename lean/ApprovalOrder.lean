import ApprovalGains
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

namespace ApprovalBound
noncomputable section
open Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C] {A : I → Finset C}
    {μ : Masses I} {W : Finset C}

/-- Extend a prefix invariant down the entire list of candidates. -/
theorem order_from_steps (P : Finset C → Prop) (start : P ∅)
    (step : ∀ W, P W → W ≠ univ → ∃ c, c ∉ W ∧ P (insert c W)) :
    ∃ l : List C, l.Nodup ∧ l.toFinset = univ ∧
      ∀ k, k ≤ l.length → P (l.take k).toFinset := by
  let aux (W : Finset C) := P W → ∃ l : List C, l.Nodup ∧ Disjoint W l.toFinset ∧
    W ∪ l.toFinset = univ ∧ ∀ k, k ≤ l.length → P (W ∪ (l.take k).toFinset)
  have build (W : Finset C) : aux W := by
    apply Finset.strongDownwardInductionOn (p := aux) (n := Fintype.card C) W _ (card_le_univ W)
    intro U ih _ valid
    by_cases full : U = univ
    · refine ⟨[], by simp, by simp, by simpa using full, fun k _ => ?_⟩
      simpa using valid
    obtain ⟨c, hc, next⟩ := step U valid full
    have inc : U ⊂ insert c U :=
      ⟨subset_insert _ _, fun bad => hc (bad (mem_insert_self _ _))⟩
    obtain ⟨l, nodup, sep, cov, pref⟩ := ih (card_le_univ _) inc next
    obtain ⟨cn, sep'⟩ := disjoint_insert_left.mp sep
    have joins (t : Finset C) : U ∪ insert c t = insert c U ∪ t := by
      ext d
      simp
    refine ⟨c :: l, List.nodup_cons.mpr ⟨by simpa using cn, nodup⟩, ?_, ?_, ?_⟩
    · rw [List.toFinset_cons]
      exact disjoint_insert_right.mpr ⟨hc, sep'⟩
    · rw [List.toFinset_cons, joins, cov]
    · intro k hk
      cases k with
      | zero => simpa using valid
      | succ k =>
        simp only [List.take_succ_cons, List.toFinset_cons, joins]
        exact pref k (Nat.le_of_succ_le_succ hk)
  obtain ⟨l, nodup, _, cov, pref⟩ := build ∅ start
  exact ⟨l, nodup, by simpa using cov, fun k hk => by simpa using pref k hk⟩

theorem choose_unselected (W : Finset C) (hne : W ≠ univ) (f : C → ℝ) :
    ∃ c, c ∉ W ∧ ∀ d, d ∉ W → f d ≤ f c := by
  have ne : (univ \ W).Nonempty := by
    by_contra bad
    apply hne
    exact eq_univ_of_forall fun c => by
      by_contra hc
      exact bad ⟨c, mem_sdiff.mpr ⟨mem_univ _, hc⟩⟩
  obtain ⟨c, hc, h⟩ := exists_max_image (univ \ W) f ne
  exact ⟨c, (mem_sdiff.mp hc).2, fun d hd => h d (mem_sdiff.mpr ⟨mem_univ _, hd⟩)⟩

/-- The extension to profiles with an empty approval ballot. -/
theorem empty_ballot (A : I → Finset C) (μ : Masses I) (i : I) (hi : A i = ∅) :
    ∃ l, Solves A μ l := by
  have grow (W : Finset C) (a : Safe A μ W) (hne : W ≠ univ) :
      ∃ c, c ∉ W ∧ Safe A μ (insert c W) := by
    obtain ⟨c, hc, h⟩ := choose_unselected W hne (gain A μ W)
    exact ⟨c, hc, a.step hc (.inl h)⟩
  obtain ⟨l, nodup, cov, h⟩ := order_from_steps _ (Safe.start A μ) grow
  refine ⟨l, nodup, cov, fun k hk => ⟨(h k hk).jr, ?_⟩⟩
  intro x _
  refine ⟨i, ?_⟩
  norm_num [utility, hi]

end
end ApprovalBound
