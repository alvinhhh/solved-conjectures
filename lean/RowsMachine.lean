import RowsProfiles
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-! A prefix outside the language stays outside it. Otherwise store its
least-letter padding to the horizon. Each step consumes one padding slot. -/

namespace BinomialRows

open scoped Classical

variable {α : Type*} [LinearOrder α] {k : ℕ}

def residual (k H t : ℕ) (w : List α) : Set (List α) :=
  {z | z.length ≤ H-t ∧ Least k (w ++ z)}

noncomputable def rowCount (α : Type*) [LinearOrder α] (k H t : ℕ) : ℕ :=
  (residual k H t '' {w : List α | w.length ≤ t}).ncard

private noncomputable def store (k n : ℕ) (w : List α) : Option (Slice α k n) :=
  if h : w.length = n ∧ Least k w then some ⟨w,h⟩ else none

private def stateRow (k H t : ℕ) : Option (Slice α k t) → Set (List α)
  | none => ∅
  | some w => residual k H t w.val

variable [Fintype α] [Nonempty α]

private def first (α : Type*) [LinearOrder α] [Fintype α] [Nonempty α] : α :=
  Finset.univ.min' Finset.univ_nonempty

private theorem first_le (x : α) : first α ≤ x :=
  Finset.min'_le _ x (Finset.mem_univ x)

private def pad (n : ℕ) (w : List α) :=
  List.replicate (n-w.length) (first α) ++ w

private theorem pad_length {n : ℕ} {w : List α} (hw : w.length ≤ n) :
    (pad n w).length = n := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

private theorem store_some (hk : 1 ≤ k) {n : ℕ} {w : List α}
    (hw : w.length ≤ n) (h : Least k w) :
    store k n (pad n w) = some ⟨pad n w, pad_length hw, (least_pad hk first_le _ _).mpr h⟩ := by
  exact dite_eq_left ⟨pad_length hw, (least_pad hk first_le _ _).mpr h⟩

private theorem store_none (hk : 1 ≤ k) (n : ℕ) {w : List α} (h : ¬ Least k w) :
    store k n (pad n w) = none := by
  exact dite_eq_right (fun hw => h ((least_pad hk first_le _ _).mp hw.2))

private theorem read_state (hk : 1 ≤ k) (H t : ℕ) {w : List α} (hw : w.length ≤ t) :
    stateRow k H t (store k t (pad t w)) = residual k H t w := by
  by_cases h : Least k w
  · rw [store_some hk hw h, stateRow]
    ext z
    change (_ ∧ Least k (pad t w ++ z)) ↔ (_ ∧ Least k (w ++ z))
    rw [pad, List.append_assoc, least_pad hk first_le]
  · rw [store_none hk t h, stateRow]
    ext z
    exact iff_of_false (fun hf => hf) (fun hh => h (least_prefix hk w z hh.2))

theorem row_class_upper (α : Type*) [LinearOrder α] [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) (H t : ℕ) :
    rowCount α k H t ≤ 1 + Fintype.card (Slice α k t) := by
  have hs : residual k H t '' {w : List α | w.length ≤ t} ⊆ stateRow k H t '' Set.univ := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨store k t (pad t w), Set.mem_univ _, read_state hk H t hw⟩
  refine (Set.ncard_le_ncard hs (Set.finite_univ.image _)).trans ?_
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, Nat.add_comm]
    using (Set.ncard_image_le (f := stateRow (α := α) k H t) Set.finite_univ)

theorem row_upper (α : Type*) [LinearOrder α] [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) (H t : ℕ) :
    rowCount α k H t ≤ 1 + capacity (Fintype.card α) k t :=
  (row_class_upper α hk H t).trans (Nat.add_le_add_left (class_upper α k t) _)

noncomputable def machine (α : Type*) [LinearOrder α] [Fintype α] [Nonempty α]
    (k H : ℕ) : DFA α (Option (Slice α k H)) where
  start := store k H (pad H [])
  step s a := s.bind (fun w => store k H (w.val.tail ++ [a]))
  accept := {s | s ≠ none}

private theorem pad_step {H : ℕ} {w : List α} (h : w.length < H) (a : α) :
    (pad H w).tail ++ [a] = pad H (w ++ [a]) := by
  have he : H - w.length = (H - (w ++ [a]).length) + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [pad, he, List.replicate_succ, List.cons_append, List.tail_cons,
      List.append_assoc]
  rfl

private theorem machine_eval (hk : 1 ≤ k) (H : ℕ) (w : List α) (hw : w.length ≤ H) :
    (machine α k H).eval w = store k H (pad H w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have h : w.length < H := by
      rw [List.length_append, List.length_singleton] at hw
      exact hw
    rw [DFA.eval_append_singleton, ih h.le]
    by_cases hl : Least k w
    · rw [store_some hk h.le hl]
      change store k H ((pad H w).tail ++ [a]) = _
      rw [pad_step h]
    · rw [store_none hk H hl, store_none hk H (fun hh => hl (least_prefix hk w [a] hh))]
      rfl

theorem machine_correct (hk : 1 ≤ k) (H : ℕ) (w : List α) (hw : w.length ≤ H) :
    w ∈ (machine α k H).accepts ↔ Least k w := by
  rw [DFA.mem_accepts, machine_eval hk H w hw]
  change store k H (pad H w) ≠ none ↔ _
  by_cases hl : Least k w
  · rw [store_some hk hw hl]
    exact iff_of_true (by simp) hl
  · rw [store_none hk H hl]
    exact iff_of_false (fun h => h rfl) hl

universe u

theorem state_upper (α : Type u) [LinearOrder α] [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) (H : ℕ) :
    ∃ (σ : Type u) (_ : Fintype σ) (M : DFA α σ),
      (∀ w : List α, w.length ≤ H → (w ∈ M.accepts ↔ Least k w)) ∧
      Fintype.card σ ≤ 1 + capacity (Fintype.card α) k H := by
  refine ⟨Option (Slice α k H), inferInstance, machine α k H, machine_correct hk H, ?_⟩
  rw [Fintype.card_option, Nat.add_comm]
  exact Nat.add_le_add_left (class_upper α k H) _

end BinomialRows
