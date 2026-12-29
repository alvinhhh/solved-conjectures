import SharedChains
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderCover
open Finset

variable {α : Type} [DecidableEq α] {C : Finset α} {r : ChainRow α}

omit [DecidableEq α] in
private theorem splitRow (r : ChainRow α) (t : ℕ) :
    fullRow r = (r.1 ++ r.2.1.take t) ++ (r.2.1.drop t ++ r.2.2) := by
  simp [fullRow, List.append_assoc, ← List.append_assoc (r.2.1.take t)]

private theorem rowSize (hr : goodRow C r) :
    C.card = r.1.length + r.2.1.length + r.1.length := by
  calc
    C.card = (fullRow r).toFinset.card := congrArg Finset.card hr.2.1.symm
    _ = (fullRow r).length := List.toFinset_card_of_nodup hr.1
    _ = _ := by simp only [fullRow, List.length_append, ← hr.2.2]

private theorem middleWeight (hr : goodRow C r) :
    rowWeight (fun S => if S.card = C.card / 2 then 1 else 0) r = 1 := by
  have size := rowSize hr
  have level (t : ℕ) (ht : t ∈ range (r.2.1.length + 1)) :
      (levelSet r t).card = r.1.length + t := by
    have nd := hr.1
    rw [splitRow r t] at nd
    rw [levelSet, List.toFinset_card_of_nodup nd.of_append_left,
      List.length_append, List.length_take, min_eq_left (Nat.le_of_lt_succ (mem_range.mp ht))]
  have hm : r.2.1.length / 2 ∈ range (r.2.1.length + 1) := mem_range.mpr (by omega)
  dsimp only [rowWeight]
  rw [sum_eq_single_of_mem _ hm]
  · rw [level _ hm, ite_eq_left (by omega)]
  · intro t ht ne
    rw [level _ ht, ite_eq_right (by omega)]

theorem chains {α : Type} [DecidableEq α] (C : Finset α) (P : List (ChainRow α))
    (h : Decomposes C P) :
    ∃ core : Fin P.length → List α, ∃ B : Fin P.length → Finset α,
      covers C Finset.univ core B ∧
      (∀ j, (core j).Nodup ∧ (core j).toFinset = C ∧ B j ⊆ C) ∧
      P.length = M C.card ∧
      (∑ j, 2 * (B j).card) + 2^C.card = (C.card+1)*P.length := by
  have good (j : Fin P.length) : goodRow C (P.get j) := h.1 _ (List.get_mem P j)
  have count (f : Finset α → ℕ) :
      (∑ j : Fin P.length, rowWeight f (P.get j)) = ∑ S ∈ C.powerset, f S :=
    (Fin.sum_univ_fun_getElem P (rowWeight f)).trans (h.2 f)
  refine ⟨fun j => fullRow (P.get j), fun j => (P.get j).1.toFinset, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have occurs := count (fun S => if S = A then 1 else 0)
    rw [sum_ite_eq' _ A, ite_eq_left (mem_powerset.mpr hA)] at occurs
    obtain ⟨j, t, heq⟩ : ∃ j : Fin P.length, ∃ t, levelSet (P.get j) t = A := by
      by_contra! hn
      simp only [rowWeight, hn, ↓reduceIte, sum_const_zero] at occurs
      exact Nat.zero_ne_one occurs
    have nd := (good j).1
    rw [splitRow _ t] at nd
    refine ⟨j, mem_univ _, _, _, splitRow _ t, nd.of_append_left, heq, ?_⟩
    rw [← heq]
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
  · intro j
    refine ⟨(good j).1, (good j).2.1, ?_⟩
    rw [← (good j).2.1]
    intro x hx
    exact List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.mp hx)))
  · have mid := count (fun S => if S.card = C.card / 2 then 1 else 0)
    have one (j : Fin P.length) := middleWeight (good j)
    rw [← sum_filter, ← powersetCard_eq_filter] at mid
    simp only [one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      card_powersetCard] at mid
    exact mid
  · have total := count (fun _ => 1)
    rw [sum_const, smul_eq_mul, mul_one, card_powerset] at total
    rw [← total, ← sum_add_distrib]
    calc
      _ = ∑ _j : Fin P.length, (C.card + 1) := by
        apply sum_congr rfl
        intro j _
        have size := rowSize (good j)
        have nd : (P.get j).1.Nodup := (good j).1.of_append_left.of_append_left
        simp only [List.toFinset_card_of_nodup nd, rowWeight, sum_const, card_range,
          smul_eq_mul, mul_one]
        omega
      _ = _ := by simp [Nat.mul_comm]


end OrderCover
