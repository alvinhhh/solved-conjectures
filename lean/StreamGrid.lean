import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer grid and its degree-dependent coefficient scales. -/
noncomputable section
namespace BinomialRows.Stream
open Finset

def scale (d n h : ℕ) := if h ≤ 1 then 1 else d^2 * n^(h-1)

abbrev Column (d P : ℕ) := Fin (d+1) → ZMod P

variable {d n P : ℕ}

def coeff (n : ℕ) (c : Column d P) (h : Fin (d+1)) := (c h).val / scale d n h

def raw (n : ℕ) (c : Column d P) (i : ℕ) :=
  P*i + ∑ h, coeff n c h * i^h.val

def rankAt (n : ℕ) (c : Column d P) (i : ℕ) := raw n c i / P

theorem scale_pos (hd : 1 ≤ d) (hn : 0 < n) (h : ℕ) : 0 < scale d n h := by
  unfold scale
  split
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hn)

theorem raw_zero (n : ℕ) (c : Column d P) : raw n c 0 = (c 0).val := by
  simp [raw,Fin.sum_univ_succ,coeff,scale]

theorem rank_zero [NeZero P] (n : ℕ) (c : Column d P) : rankAt n c 0 = 0 := by
  rw [rankAt,raw_zero,Nat.div_eq_of_lt (c 0).val_lt]

theorem raw_mono (n : ℕ) (c : Column d P) : Monotone (raw n c) := by
  intro i j h
  unfold raw
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (sum_le_sum fun _ _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem ranks_mono (n : ℕ) (c : Column d P) : Monotone (rankAt n c) := by
  intro i j h
  exact Nat.div_le_div_right (raw_mono n c h)

private theorem step_pow (h i : ℕ) (hi : i+1 ≤ n) :
    (i+1)^h ≤ i^h + h*n^(h-1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    cases h with
    | zero => simp
    | succ h =>
      rw [pow_succ (i+1) (h+1),pow_succ i (h+1),Nat.add_sub_cancel]
      have hm := Nat.mul_le_mul_right (i+1) ih
      rw [Nat.add_sub_cancel] at hm
      have he := Nat.mul_le_mul_left ((h+1)*n^h) hi
      have hf := Nat.pow_le_pow_left (show i ≤ n by omega) (h+1)
      rw [pow_succ n] at hf ⊢
      nlinarith only [hm,he,hf]

variable [NeZero P]

private theorem term_step (c : Column d P) (h : Fin (d+1)) (i : ℕ) (hi : i+1 ≤ n) :
    d*(coeff n c h*(i+1)^h.val) ≤
      d*(coeff n c h*i^h.val) + (P + if h.val = 1 then d*P else 0) := by
  have hraw : coeff n c h * scale d n h.val ≤ P :=
    (Nat.div_mul_le_self _ _).trans (c h).val_lt.le
  have ht : d*(h.val*n^(h.val-1))*coeff n c h ≤
      P + if h.val = 1 then d*P else 0 := by
    by_cases h1 : h.val = 1
    · simp [scale,h1] at hraw
      simpa only [h1,Nat.sub_self,pow_zero,Nat.one_mul,mul_one,ite_true] using
        (Nat.mul_le_mul_left d hraw).trans (Nat.le_add_left _ (P : ℕ))
    by_cases h0 : h.val = 0
    · simp [h0]
    rw [scale,ite_eq_right (by omega)] at hraw
    rw [ite_eq_right h1,add_zero]
    have ht := Nat.mul_le_mul_left d (show h.val ≤ d by omega)
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans
      (by rw [← sq,mul_comm]; exact hraw)
  have he := Nat.mul_le_mul_left d (Nat.mul_le_mul_left (coeff n c h) (step_pow h.val i hi))
  nlinarith only [he,ht]

theorem raw_step (c : Column d P) (hd : 1 ≤ d) (i : ℕ) (hi : i+1 ≤ n) :
    raw n c (i+1) ≤ raw n c i + 3*P := by
  let t (x : ℕ) (j : Fin d) := coeff n c j.succ*x^j.succ.val
  have he : ∑ j : Fin d, d*t (i+1) j ≤
      ∑ j : Fin d, (d*t i j + (P + if j = ⟨0,hd⟩ then d*P else 0)) := by
    apply sum_le_sum
    intro j _
    have hj : j.succ.val = 1 ↔ j = ⟨0,hd⟩ := by simp [Fin.ext_iff]
    simpa only [hj] using term_step c j.succ i hi
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_ite_eq',mem_univ,
    ite_true] at he
  rw [raw,raw,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one]
  apply Nat.le_of_mul_le_mul_left _ hd
  unfold t at he
  nlinarith only [he]

theorem rank_slope (c : Column d P) (hd : 1 ≤ d) (i l : ℕ) (hil : i ≤ l) (hl : l ≤ n) :
    rankAt n c l ≤ rankAt n c i + 3*(l-i) := by
  induction l, hil using Nat.le_induction with
  | base => simp
  | succ l hi ih =>
    have hs : rankAt n c (l+1) ≤ rankAt n c l + 3 := by
      unfold rankAt
      have hp := NeZero.pos P
      have hf := Nat.div_le_div_right (c:=P) (raw_step c hd l hl)
      rw [Nat.add_mul_div_right _ _ hp] at hf
      exact hf
    have := ih (by omega)
    omega

end BinomialRows.Stream

#print axioms BinomialRows.Stream.scale
#print axioms BinomialRows.Stream.Column
#print axioms BinomialRows.Stream.coeff
#print axioms BinomialRows.Stream.raw
#print axioms BinomialRows.Stream.rankAt
#print axioms BinomialRows.Stream.scale_pos
#print axioms BinomialRows.Stream.raw_zero
#print axioms BinomialRows.Stream.rank_zero
#print axioms BinomialRows.Stream.raw_mono
#print axioms BinomialRows.Stream.ranks_mono
#print axioms BinomialRows.Stream.raw_step
#print axioms BinomialRows.Stream.rank_slope
