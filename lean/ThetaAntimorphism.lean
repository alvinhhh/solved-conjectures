import ThetaCount

/-! Word maps that reverse concatenation and are their own inverse. -/
namespace ThetaWords

variable {α : Type*}

/-- A self-inverse word map that reverses concatenation is reversal followed by a letter map
that is its own inverse. -/
theorem word_involution (θ : List α → List α) (hθ : Function.Involutive θ)
    (hanti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) :
    ∃ τ : α → α, Function.Involutive τ ∧ ∀ w : List α, θ w = w.reverse.map τ := by
  have hnil : θ [] = [] := by
    have h := congrArg List.length (hanti [] [])
    rw [List.append_nil, List.length_append] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hne : ∀ a : α, θ [a] ≠ [] := by
    intro a h
    have h2 := hθ [a]
    rw [h, hnil] at h2
    exact List.cons_ne_nil a [] h2.symm
  have hlen : ∀ w : List α, w.length ≤ (θ w).length := by
    intro w
    induction w with
    | nil => exact Nat.zero_le _
    | cons a w ih =>
      have h := hanti [a] w
      rw [List.singleton_append] at h
      rw [h, List.length_append, List.length_cons]
      have hpos := List.length_pos_iff.mpr (hne a)
      omega
  have hone : ∀ a : α, ∃ b : α, θ [a] = [b] := by
    intro a
    have h1 := hlen (θ [a])
    rw [hθ [a], List.length_singleton] at h1
    have h2 := List.length_pos_iff.mpr (hne a)
    exact List.length_eq_one_iff.mp (by omega)
  choose τ hτ using hone
  have hall : ∀ w : List α, θ w = w.reverse.map τ := by
    intro w
    induction w with
    | nil => exact hnil
    | cons a w ih =>
      have h := hanti [a] w
      rw [List.singleton_append] at h
      rw [h, ih, hτ a]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  refine ⟨τ, fun a => ?_, hall⟩
  have h := hθ [a]
  rw [hτ a, hτ (τ a)] at h
  exact (List.cons.inj h).1

/-- The counted words for a word map of this form, stated without positions. -/
theorem outputs_iff [DecidableEq α] {θ : List α → List α} {τ : α → α}
    (hθ : ∀ w : List α, θ w = w.reverse.map τ) {u v : List α} :
    u ∈ fixedOutputs τ v ↔
      θ u = u ∧ ∃ x y : List α, v = x ++ y ∧ u = θ y ++ x := by
  rw [mem_fixedOutputs_iff, hθ u]
  constructor
  · rintro ⟨hu, i, -, rfl⟩
    exact ⟨hu, v.take i, v.drop i, (List.take_append_drop i v).symm, by rw [hθ]⟩
  · rintro ⟨hu, x, y, rfl, rfl⟩
    refine ⟨hu, x.length, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · rw [List.drop_left, List.take_left, hθ]

end ThetaWords

#print axioms ThetaWords.word_involution
#print axioms ThetaWords.outputs_iff
