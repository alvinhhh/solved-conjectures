import CubicCross
import CubicGrid
import CubicRows
import Mathlib.Data.Finset.Sort

/-! At length at least 323, the same cut works for all parameters.
Only two selected letters are used, even over a larger alphabet. -/
namespace BinomialRows.Cubic

abbrev Family (n : ℕ) := ↥(grid ((n-3)/80))

def cut (n : ℕ) := 40*((n-3)/80)+2

theorem family_size (n : ℕ) (hn : 323 ≤ n) :
    n^3 ≤ (128 * 160^3) * Fintype.card (Family n) := by
  let B := (n-3)/80
  have hb : 4 ≤ B := by omega
  have ha : n ≤ 160*B := by omega
  have hw : Fintype.card (Family n) = (grid B).card := Fintype.card_coe _
  rw [hw]
  calc
    n^3 ≤ (160*B)^3 := Nat.pow_le_pow_left ha _
    _ = 160^3 * B^3 := mul_pow _ _ _
    _ ≤ 160^3 * (128 * (grid B).card) := Nat.mul_le_mul_left _ (grid_many B hb)
    _ = _ := by rw [← mul_assoc, mul_comm (160^3) 128]

private theorem binary_family (n : ℕ) (hn : 323 ≤ n) :
    ∃ x y : Family n → Bits,
      (∀ a, (x a).length = cut n) ∧
      (∀ a b, (x a ++ y b).length = n) ∧
      (∀ a, Single (x a ++ y a)) ∧
      ∀ a b, a ≠ b → ¬ Least 3 (x a ++ y b) ∨ ¬ Least 3 (x b ++ y a) := by
  let B := (n-3)/80
  let N := n-(16*B+1)
  have hN : 64*B+2 ≤ N := by omega
  have valid (a : Family n) : Valid B a.val := grid_valid a.property
  choose x y hp using fun a : Family n => pieces_exist (valid a) hN
  have mix (a b : Family n) := splice (valid b) hN (hp a) (hp b)
  refine ⟨x,y,?_,?_,fun a => self_single (valid a) (mix a a),?_⟩
  · intro a
    rw [word_length, (hp a).1.1, (hp a).1.2.1]
    change 32*B+1 + (8*B+1) = 40*B+2
    omega
  · intro a b
    rw [word_length, (mix a b).1, (mix a b).2.1]
    omega
  · intro a b hab
    rcases ordered (valid a) (valid b) (fun h => hab (Subtype.ext h)) with h | h
    · exact Or.inl (higher_reject (valid a) (valid b) hN h (mix a b))
    · exact Or.inr (higher_reject (valid b) (valid a) hN h (mix b a))

variable {α : Type*} [LinearOrder α] [Fintype α]

theorem fooling_family (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n) :
    ∃ x y : Family n → List α,
      (∀ a, (x a).length = cut n) ∧
      (∀ a b, (x a ++ y b).length = n) ∧
      (∀ a, Single (x a ++ y a)) ∧
      ∀ a b, a ≠ b → ¬ Least 3 (x a ++ y b) ∨ ¬ Least 3 (x b ++ y a) := by
  let e : Fin 2 ↪o α := Finset.univ.orderEmbOfCardLe (by simpa using hq)
  obtain ⟨x,y,hx,hl,hd,ho⟩ := binary_family n hn
  refine ⟨fun a => (x a).map e, fun a => (y a).map e, ?_, ?_, ?_, ?_⟩
  · simpa using hx
  · intro a b
    rw [← List.map_append, List.length_map, hl]
  · intro a
    rw [← List.map_append, single_map]
    exact hd a
  · intro a b hab
    rw [← List.map_append, ← List.map_append, least_map e (by decide), least_map e (by decide)]
    exact ho a b hab

end BinomialRows.Cubic
