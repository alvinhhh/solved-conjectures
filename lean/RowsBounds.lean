import RowsBinary
import RowsFixed
import RowsRestriction
import Mathlib.Data.Finset.Sort

/-! Bounds for the literal scattered-subword language. -/

namespace BinomialRows

open TernaryRows (Letter Word)

theorem occ_pair (x y : Letter) (w : Word) : occ [x,y] w = TernaryRows.pairs x y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [occ, TernaryRows.pairs, occ_one, ih]
    simp only [eq_comm (a := x) (b := a)]

theorem ternary_equivalent (v w : Word) :
    Equivalent 2 v w ↔ TernaryRows.Equivalent v w := by
  constructor
  · intro h
    constructor
    · intro x
      rw [← occ_one, ← occ_one]
      exact h [x] (by simp)
    · intro x y
      rw [← occ_pair, ← occ_pair]
      exact h [x,y] (by simp)
  · rintro ⟨hc,hp⟩ p hl
    cases p with
    | nil => simp only [occ]
    | cons x p =>
      cases p with
      | nil => rw [occ_one, occ_one, hc]
      | cons y p =>
        cases p with
        | nil => rw [occ_pair, occ_pair, hp]
        | cons => simp at hl

theorem ternary_least (w : Word) : Least 2 w ↔ TernaryRows.Least w := by
  simp only [Least, ternary_equivalent, TernaryRows.Least, TernaryRows.Earlier]

theorem ternary_rows (H t : ℕ) : rowCount Letter 2 H t = TernaryRows.rowCount H t := by
  have eq : (residual 2 H t : Word → Set Word) = TernaryRows.residual H t := by
    funext w
    ext z
    exact and_congr_right (fun _ => ternary_least (w ++ z))
  rw [rowCount, eq]
  rfl

theorem ternary_classes (n : ℕ) :
    Fintype.card (Slice Letter 2 n) ≤ (n+1)^2 * (n^2+1)^3 := by
  let f : Slice Letter 2 n → TernaryRows.FixedWord n := fun w =>
    ⟨w.val, w.property.1, (ternary_least _).mp w.property.2⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun s : TernaryRows.FixedWord n => s.val) h)
  exact (Fintype.card_le_of_injective f hi).trans (TernaryRows.class_upper n)

theorem ternary_row_upper (H t : ℕ) :
    rowCount Letter 2 H t ≤ 1 + (t+1)^2 * (t^2+1)^3 :=
  (row_class_upper Letter (by decide : 1 ≤ 2) H t).trans
    (Nat.add_le_add_left (ternary_classes t) _)

theorem ternary_state_upper (H : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA Letter σ),
      (∀ w : Word, w.length ≤ H → (w ∈ M.accepts ↔ Least 2 w)) ∧
      Fintype.card σ ≤ 1 + (H+1)^2 * (H^2+1)^3 := by
  refine ⟨Option (Slice Letter 2 H), inferInstance, machine Letter 2 H,
    machine_correct (by decide) H, ?_⟩
  rw [Fintype.card_option, Nat.add_comm]
  exact Nat.add_le_add_left (ternary_classes H) _

/-- The two examples from the tables, with the prefix budget t. -/
theorem example_rows (H t : ℕ) (h : 306 ≤ min t (H-t)) :
    ((min t (H-t) / 102)^5 ≤ rowCount Letter 2 H t ∧
      rowCount Letter 2 H t ≤ 1 + (t+1)^2 * (t^2+1)^3) ∧
    rowCount (Fin 2) 3 H t ≤ 1 + (t+1) * (t^2+1) * (t^3+1)^2 := by
  refine ⟨⟨?_, ternary_row_upper H t⟩, binary_row_upper H t⟩
  rw [ternary_rows]
  exact TernaryRows.quintic H t h

variable {α : Type*} [LinearOrder α] [Fintype α]

theorem quintic (hq : 3 ≤ Fintype.card α) (H t : ℕ) (h : 306 ≤ min t (H-t)) :
    (min t (H-t) / 102)^5 ≤ rowCount α 2 H t := by
  let e : Fin 3 ↪o α := Finset.univ.orderEmbOfCardLe (by simpa using hq)
  refine (TernaryRows.quintic H t h).trans ?_
  rw [← ternary_rows]
  exact row_mono e (by decide) H t

theorem state_lower (hq : 3 ≤ Fintype.card α) {H : ℕ} (h : 612 ≤ H)
    {σ : Type*} [Fintype σ] (M : DFA α σ)
    (hc : ∀ w : List α, w.length ≤ H → (w ∈ M.accepts ↔ Least 2 w)) :
    (H / 204)^5 ≤ Fintype.card σ := by
  let e : Fin 3 ↪o α := Finset.univ.orderEmbOfCardLe (by simpa using hq)
  apply TernaryRows.state_lower h (M.comap e)
  intro w hw
  rw [DFA.accepts_comap]
  change w.map e ∈ M.accepts ↔ TernaryRows.Least w
  rw [hc _ (by simpa only [List.length_map] using hw), least_map e (by decide), ternary_least]

end BinomialRows
