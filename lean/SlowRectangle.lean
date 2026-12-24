import SlowDefs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The sum-chromatic value of a rectangle of row cliques with column-only extra edges. -/
namespace Slow
open Finset

private theorem tri_range (n : ℕ) : ∑ i ∈ range n, (i + 1) = (n + 1).choose 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hch : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 :=
      (Nat.choose_succ_succ' (k + 1) 1).trans (congrArg (· + (k + 1).choose 2)
        (Nat.choose_one_right (k + 1)))
    rw [sum_range_succ, ih, hch]
    omega

private theorem tri_le : ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ x ∈ s, 0 < x) →
    (k + 1).choose 2 ≤ ∑ x ∈ s, x := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < 2)]
    exact Nat.zero_le _
  | succ k ih =>
    intro s hs hpos
    have hne : s.Nonempty := card_pos.mp (by omega)
    have hM : s.max' hne ∈ s := s.max'_mem hne
    have hcard : (s.erase (s.max' hne)).card = k := by
      have := card_erase_of_mem hM
      omega
    have hlow := ih (s.erase (s.max' hne)) hcard (fun x hx => hpos x (mem_of_mem_erase hx))
    have hbig : k + 1 ≤ s.max' hne := by
      have hsub : s ⊆ (range (s.max' hne + 1)).erase 0 := by
        intro x hx
        rw [mem_erase, mem_range]
        exact ⟨(hpos x hx).ne', Nat.lt_succ_of_le (s.le_max' x hx)⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)), card_range, hs] at hle
      omega
    have hsum : s.max' hne + ∑ x ∈ s.erase (s.max' hne), x = ∑ x ∈ s, x :=
      add_sum_erase s (fun x => x) hM
    have hch : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 :=
      (Nat.choose_succ_succ' (k + 1) 1).trans (congrArg (· + (k + 1).choose 2)
        (Nat.choose_one_right (k + 1)))
    omega

private theorem shift_left {n : ℕ} (c : Fin n) :
    Function.Injective (fun j : Fin n => c + j) := by
  intro j j' h
  have h' : (c.val + j.val) % n = (c.val + j'.val) % n := congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.add_left_cancel' c.val h').eq_of_lt_of_lt j.isLt j'.isLt)

private theorem shift_right {n : ℕ} (j : Fin n) :
    Function.Injective (fun c : Fin n => c + j) := by
  intro c c' h
  have h' : (c.val + j.val) % n = (c'.val + j.val) % n := congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.add_right_cancel' j.val h').eq_of_lt_of_lt c.isLt c'.isLt)

private theorem row_sum {n : ℕ} (c : Fin n) :
    ∑ j : Fin n, ((c + j).val + 1) = (n + 1).choose 2 := by
  have h1 : ∑ j : Fin n, ((c + j).val + 1) = ∑ j : Fin n, (j.val + 1) :=
    (shift_left c).bijective_of_finite.sum_comp (fun j : Fin n => j.val + 1)
  have h2 : ∑ j : Fin n, (j.val + 1) = ∑ i ∈ range n, (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => i + 1) n
  rw [h1, h2, tri_range]

/-- The cyclic colouring: shift each row by its index and use the positive colours `1, …, n`. -/
private def cyc {m n : ℕ} (hmn : m ≤ n) (a : Fin m × Fin n) : ℕ :=
  (Fin.castLE hmn a.1 + a.2).val + 1

theorem rectangle {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m × Fin n))
    (hrow : ∀ a b : Fin m × Fin n, a.1 = b.1 → a ≠ b → G.Adj a b)
    (hsub : ∀ a b : Fin m × Fin n, G.Adj a b → a.1 = b.1 ∨ a.2 = b.2) :
    chromatic G univ = m * (n + 1).choose 2 := by
  have hcol : Coloring G univ (cyc hmn) := by
    refine ⟨?_, fun x _ => Nat.succ_pos _⟩
    intro a _ b _ hab heq
    have heq' : (Fin.castLE hmn a.1 + a.2).val + 1 = (Fin.castLE hmn b.1 + b.2).val + 1 := heq
    have hval : Fin.castLE hmn a.1 + a.2 = Fin.castLE hmn b.1 + b.2 :=
      Fin.ext (Nat.add_right_cancel heq')
    rcases hsub a b hab with h | h
    · rw [h] at hval
      exact G.ne_of_adj hab (Prod.ext h (shift_left (Fin.castLE hmn b.1) hval))
    · rw [h] at hval
      exact G.ne_of_adj hab
        (Prod.ext (Fin.castLE_injective hmn (shift_right b.2 hval)) h)
  have hsum : ∑ x : Fin m × Fin n, cyc hmn x = m * (n + 1).choose 2 := by
    have hr : ∀ i : Fin m, ∑ j : Fin n, cyc hmn (i, j) = (n + 1).choose 2 :=
      fun i => row_sum (Fin.castLE hmn i)
    rw [Fintype.sum_prod_type, sum_congr rfl (fun i _ => hr i), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hlow : ∀ f : Fin m × Fin n → ℕ, Coloring G univ f →
      m * (n + 1).choose 2 ≤ ∑ x : Fin m × Fin n, f x := by
    intro f hf
    have hrowle : ∀ i : Fin m, (n + 1).choose 2 ≤ ∑ j : Fin n, f (i, j) := by
      intro i
      have hinj : Function.Injective (fun j : Fin n => f (i, j)) := by
        intro j j' hjj
        by_contra hne
        exact hf.1 (i, j) (mem_univ _) (i, j') (mem_univ _)
          (hrow (i, j) (i, j') rfl (fun h => hne (congrArg Prod.snd h))) hjj
      have himg : ∑ x ∈ univ.image (fun j : Fin n => f (i, j)), x = ∑ j : Fin n, f (i, j) :=
        sum_image (fun a _ b _ h => hinj h)
      rw [← himg]
      apply tri_le n
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      · intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact hf.2 (i, j) (mem_univ _)
    rw [Fintype.sum_prod_type]
    calc m * (n + 1).choose 2 = ∑ _i : Fin m, (n + 1).choose 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, f (i, j) := sum_le_sum (fun i _ => hrowle i)
  unfold chromatic
  apply le_antisymm
  · exact Nat.sInf_le ⟨cyc hmn, hcol, hsum⟩
  · refine le_csInf ⟨m * (n + 1).choose 2, cyc hmn, hcol, hsum⟩ ?_
    rintro k ⟨f, hf, rfl⟩
    exact hlow f hf

end Slow

#print axioms Slow.rectangle
