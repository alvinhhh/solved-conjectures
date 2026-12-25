import ThetaShape
import ThetaMixed
import ThetaAntimorphism

/-! The sharp bound for palindromic conjugates of a nonfixed word. -/
namespace ThetaWords

variable {α : Type*}

/-- Three square representations exclude a fourth and exclude a proper middle cut. -/
theorem triple_exclusion {τ : α → α} (ht : Function.Involutive τ)
    (w : ℕ → α) (n a b c : ℕ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hb : Rep τ w n b) (hc : Rep τ w n c)
    (hab : a < b) (hbc : b < c) :
    (∀ d : ℕ, c < d → Rep τ w n d → False) ∧
    (∀ j : ℕ, 0 < j → 2*j < n → Middle τ w n j → False) := by
  have hs := shape ht hw ha hb hc hab hbc
  constructor
  · intro d hcd hd
    have hs' := shape ht hw hb hc hd hbc hcd
    have hle := Nat.le_of_dvd hc.pos hs.dv
    have hm := hs'.minimal _ (by omega) hs.per
    exact (not_lt_of_ge (hm.trans hle)) hs'.large
  · intro j hj hsml hm
    exact no_middle ht hw ha hc hm hj hsml (separation ht hw ha hb hab hs) hs

/-- In fact there are at most three successful cut positions. -/
theorem three_cuts [DecidableEq α] {τ : α → α} {v : List α}
    (ht : Function.Involutive τ) (hv : v.reverse.map τ ≠ v) :
    (successfulCuts τ v).card ≤ 3 := by
  cases v with
  | nil => exact False.elim (hv rfl)
  | cons a v =>
    let : Inhabited α := ⟨a⟩
    exact cuts_bound ht hv (triple_exclusion ht)

/-- The maximum number of distinct outputs is at most three. -/
theorem three_outputs [DecidableEq α] {τ : α → α} {v : List α}
    (ht : Function.Involutive τ) (hv : v.reverse.map τ ≠ v) :
    (fixedOutputs τ v).card ≤ 3 :=
  le_trans Finset.card_image_le (three_cuts ht hv)

/-- This statement quantifies over the word maps themselves. The membership
condition describes precisely the fixed conjugates, independently of the cut. -/
theorem conjugate_bound {θ : List α → List α} (hθ : Function.Involutive θ)
    (hanti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) (v : List α) (hv : θ v ≠ v) :
    ∃ s : Finset (List α), s.card ≤ 3 ∧ ∀ u : List α,
      u ∈ s ↔ θ u = u ∧ ∃ x y : List α, v = x ++ y ∧ u = θ y ++ x := by
  classical
  obtain ⟨τ, ht, hall⟩ := word_involution θ hθ hanti
  rw [hall v] at hv
  exact ⟨fixedOutputs τ v, three_outputs ht hv, fun _ => outputs_iff hall⟩

/-- Currie, Maity and Rampersad, Example 4.7(2). -/
theorem attained : (fixedOutputs exampleMap exampleWord).card = 3 :=
  Nat.le_antisymm (three_outputs exampleMap_involutive exampleWord_not_fixed) example_three_le

/-- Attainment in exactly the same word-map formulation as the upper bound. -/
theorem sharpness :
    ∃ (θ : List (Fin 3) → List (Fin 3)) (v : List (Fin 3)) (s : Finset (List (Fin 3))),
      Function.Involutive θ ∧ (∀ u w, θ (u ++ w) = θ w ++ θ u) ∧ θ v ≠ v ∧
      s.card = 3 ∧ ∀ u, u ∈ s ↔ θ u = u ∧ ∃ x y, v = x ++ y ∧ u = θ y ++ x := by
  refine ⟨fun v => v.reverse.map exampleMap, exampleWord, fixedOutputs exampleMap exampleWord,
    ?_, ?_, exampleWord_not_fixed, attained, fun _ => outputs_iff (fun _ => rfl)⟩
  · intro v
    have he : exampleMap ∘ exampleMap = id := funext exampleMap_involutive
    simp only [← List.map_reverse, List.reverse_reverse, List.map_map, he, List.map_id]
  · intro u w
    simp only [List.reverse_append, List.map_append]

end ThetaWords

#print axioms ThetaWords.triple_exclusion
#print axioms ThetaWords.three_cuts
#print axioms ThetaWords.three_outputs
#print axioms ThetaWords.conjugate_bound
#print axioms ThetaWords.attained
#print axioms ThetaWords.sharpness
