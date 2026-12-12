import RowsShuffle
import RowsMachine
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Prod

/-! At fixed length, the counts of 0, 01, 001 and 011 suffice at order
three. These are positions in the full profile, so no rounding is needed. -/

namespace BinomialRows

private theorem binary_length (w : List (Fin 2)) :
    w.length = occ [0] w + occ [1] w := by
  simp only [occ_one]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
      simp +decide [ih] <;> omega

theorem binary_equivalent {v w : List (Fin 2)} (hl : v.length = w.length)
    (hz : occ [0] v = occ [0] w) (hp : occ [0,1] v = occ [0,1] w)
    (hlf : occ [0,0,1] v = occ [0,0,1] w) (hrt : occ [0,1,1] v = occ [0,1,1] w) :
    Equivalent 3 v w := by
  have h1 (a : Fin 2) : occ [a] v = occ [a] w := by
    rw [binary_length v, binary_length w, hz] at hl
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
    · exact hz
    · exact Nat.add_left_cancel hl
  have hs (a b : Fin 2) : occ [a,b] v + occ [b,a] v = occ [a,b] w + occ [b,a] w := by
    have e := shuffle_two a b v
    rw [h1 a, h1 b, shuffle_two] at e
    exact Nat.add_right_cancel e.symm
  have h2 (a b : Fin 2) : occ [a,b] v = occ [a,b] w := by
    have h00 := hs 0 0
    have h01 := hs 0 1
    have h11 := hs 1 1
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) b with rfl | rfl <;> omega
  have ht (a b c : Fin 2) :
      occ [a,b,c] v + occ [b,a,c] v + occ [b,c,a] v =
      occ [a,b,c] w + occ [b,a,c] w + occ [b,c,a] w := by
    have e := shuffle_three a b c v
    rw [h1 a, h2 b c, shuffle_three] at e
    exact Nat.add_right_cancel (Nat.add_right_cancel e.symm)
  have h3 (a b c : Fin 2) : occ [a,b,c] v = occ [a,b,c] w := by
    have t000 := ht 0 0 0
    have t001 := ht 0 0 1
    have t010 := ht 0 1 0
    have t101 := ht 1 0 1
    have t110 := ht 1 1 0
    have t111 := ht 1 1 1
    have bit := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1)
    rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;>
      rcases bit c with rfl | rfl <;> omega
  intro p hlen
  match p with
  | [] => simp only [occ]
  | [a] => exact h1 a
  | [a,b] => exact h2 a b
  | [a,b,c] => exact h3 a b c
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

private def slot {n : ℕ} (w : Slice (Fin 2) 3 n) (p : List (Fin 2)) :
    Fin (n ^ p.length + 1) :=
  ⟨occ p w.val, Nat.lt_succ_of_le (by
    have h := occ_bound p w.val
    rw [w.property.1] at h
    exact h.trans (Nat.choose_le_pow n p.length))⟩

private def key {n : ℕ} (w : Slice (Fin 2) 3 n) :
    Fin (n+1) × Fin (n^2+1) × Fin (n^3+1) × Fin (n^3+1) :=
  (⟨occ [0] w.val, Nat.lt_succ_of_le (by
    rw [occ_one]
    exact List.count_le_length.trans_eq w.property.1)⟩,
   slot w [0,1], slot w [0,0,1], slot w [0,1,1])

private theorem key_injective {n : ℕ} : Function.Injective (key (n := n)) := by
  intro v w he
  simp only [key, Prod.mk.injEq, Fin.ext_iff, slot] at he
  obtain ⟨hz,hp,hlf,hrt⟩ := he
  have equiv := binary_equivalent (v.property.1.trans w.property.1.symm) hz hp hlf hrt
  have rev : Equivalent 3 w.val v.val := fun p hh => (equiv p hh).symm
  apply Subtype.ext
  exact Std.Trichotomous.trichotomous (r := List.Lex (· < ·)) _ _
    (w.property.2 _ equiv) (v.property.2 _ rev)

theorem binary_classes (n : ℕ) :
    Fintype.card (Slice (Fin 2) 3 n) ≤ (n+1) * (n^2+1) * (n^3+1)^2 := by
  have h := Fintype.card_le_of_injective key (key_injective (n := n))
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two, Nat.mul_assoc] using h

theorem binary_row_upper (H t : ℕ) :
    rowCount (Fin 2) 3 H t ≤ 1 + (t+1) * (t^2+1) * (t^3+1)^2 :=
  (row_class_upper (Fin 2) (by decide : 1 ≤ 3) H t).trans (Nat.add_le_add_left (binary_classes t) _)

theorem binary_state_upper (H : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA (Fin 2) σ),
      (∀ w : List (Fin 2), w.length ≤ H → (w ∈ M.accepts ↔ Least 3 w)) ∧
      Fintype.card σ ≤ 1 + (H+1) * (H^2+1) * (H^3+1)^2 := by
  refine ⟨Option (Slice (Fin 2) 3 H), inferInstance, machine (Fin 2) 3 H,
    machine_correct (by decide) H, ?_⟩
  rw [Fintype.card_option, Nat.add_comm]
  exact Nat.add_le_add_left (binary_classes H) _

end BinomialRows
