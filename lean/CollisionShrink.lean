import CollisionRound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Shrink a lattice point without changing its parity or its side of any ternary hyperplane. -/

namespace OrderCollision

open Finset
variable {ι : Type} [Fintype ι]

def value (a u : ι → ℤ) : ℤ := ∑ i, a i * u i

def ternary (a : ι → ℤ) : Prop := ∀ i, |a i| ≤ 1

structure Contracts (x y : ℤ) : Prop where
  zero : y = 0 ↔ x = 0
  positive : 0 < y ↔ 0 < x
  size : |y| ≤ |x|

theorem Contracts.trans {x y z : ℤ} (h : Contracts x y) (j : Contracts y z) :
    Contracts x z :=
  ⟨j.zero.trans h.zero, j.positive.trans h.positive, j.size.trans h.size⟩

theorem nonneg_step (m k x t : ℤ) (hk : 0 < k) (hm : 4*k < m)
    (hx : 0 ≤ x) (he : 4 * |k*x - m*t| < m) :
    0 ≤ x-2*t ∧ x-2*t ≤ x ∧ (x-2*t = 0 ↔ x = 0) ∧
      (m ≤ x → x-2*t < x) := by
  have mp : 0 < m := by omega
  have hi := le_abs_self (k*x - m*t)
  have lo := neg_le_abs (k*x - m*t)
  have ht : 0 ≤ t := by
    by_contra! neg
    have hneg : t ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left hneg mp.le, mul_nonneg hk.le hx]
  have hdec : m ≤ x → x-2*t < x := by
    intro h
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hx
    by_contra! hn
    have : t = 0 := by omega
    subst t
    nlinarith
  by_cases ha : x = 0
  · subst x
    have ht0 : t = 0 := by
      by_contra hn
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) mp.le
      nlinarith
    exact ⟨by omega, by omega, by omega, hdec⟩
  have hpos : 0 < x-2*t := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega)
      (show 0 ≤ m-2*k by omega)
    by_contra! hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos mp.le hn
    nlinarith
  exact ⟨hpos.le, by omega, by omega, hdec⟩

theorem scalar_step (m k x t : ℤ) (hk : 0 < k) (hm : 4*k < m)
    (he : 4 * |k*x - m*t| < m) :
    Contracts x (x-2*t) ∧ (m ≤ |x| → |x-2*t| < |x|) := by
  rcases le_total 0 x with h | h
  · obtain ⟨p, q, z, s⟩ := nonneg_step m k x t hk hm h he
    rw [abs_of_nonneg h, abs_of_nonneg p]
    exact ⟨⟨z, by omega, by rw [abs_of_nonneg h, abs_of_nonneg p]; exact q⟩, s⟩
  · have he' : 4 * |k*(-x) - m*(-t)| < m := by
      rw [show k*(-x)-m*(-t) = -(k*x-m*t) by ring, abs_neg]
      exact he
    obtain ⟨p, q, z, s⟩ := nonneg_step m k (-x) (-t) hk hm (by omega) he'
    have hh : x-2*t ≤ 0 := by omega
    rw [abs_of_nonpos h, abs_of_nonpos hh]
    exact ⟨⟨by omega, by omega, by rw [abs_of_nonpos h, abs_of_nonpos hh]; omega⟩, by omega⟩

def base (ι : Type) [Fintype ι] : ℕ := 4 * (Fintype.card ι + 1)

def radius (ι : Type) [Fintype ι] : ℕ := 4 * (base ι ^ Fintype.card ι)

theorem row_error (a u v : ι → ℤ) (k m : ℤ) (hm : 0 < m) (ha : ternary a)
    (he : ∀ i, |(base ι : ℤ) * (k * u i - m * v i)| < m) :
    4 * |k * value a u - m * value a v| < m := by
  have eq : (base ι : ℤ) * (k * value a u - m * value a v) =
      ∑ i, a i * ((base ι : ℤ) * (k * u i - m * v i)) := by
    unfold value
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have b : 0 ≤ (base ι : ℤ) := by omega
  have bound : (base ι : ℤ) * |k * value a u - m * value a v| ≤
      (Fintype.card ι : ℤ) * m := by
    calc
      _ = |(base ι : ℤ) * (k * value a u - m * value a v)| := by
        rw [abs_mul, abs_of_nonneg b]
      _ ≤ ∑ i, |a i * ((base ι : ℤ) * (k * u i - m * v i))| := by
        rw [eq]
        exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, m := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (he i).le
      _ = _ := by simp
  have be : (base ι : ℤ) = 4 * ((Fintype.card ι : ℤ) + 1) := by simp [base]
  rw [be] at bound
  by_contra! h
  nlinarith only [hm, bound, mul_le_mul_of_nonneg_left h
    (show 0 ≤ (Fintype.card ι : ℤ) + 1 by omega)]

def shrinks (u w : ι → ℤ) : Prop :=
  (∀ i, w i % 2 = u i % 2) ∧
    ∀ a, ternary a → Contracts (value a u) (value a w)

theorem shrinks_self (u : ι → ℤ) : shrinks u u :=
  ⟨fun _ => rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl, le_rfl⟩⟩

theorem shrinks_trans {u v w : ι → ℤ} (h : shrinks u v) (j : shrinks v w) :
    shrinks u w :=
  ⟨fun i => (j.1 i).trans (h.1 i), fun a ha => (h.2 a ha).trans (j.2 a ha)⟩

theorem shrink_once (u : ι → ℤ) (n : ℕ) (hn : radius ι < n+1)
    (hu : ∀ i, |u i| ≤ ((n+1 : ℕ) : ℤ)) :
    ∃ w, shrinks u w ∧ ∀ i, |w i| ≤ (n : ℤ) := by
  let m : ℤ := ((n+1 : ℕ) : ℤ)
  have hm : 0 < m := by unfold m; omega
  have hb : 0 < base ι := by unfold base; omega
  obtain ⟨k, v, hk, hk', he⟩ := approximate u m hm (base ι) hb
  have hsmall : 4*k < m := by unfold radius at hn; unfold m; omega
  let w : ι → ℤ := fun i => u i - 2 * v i
  have step : ∀ a, ternary a → Contracts (value a u) (value a w) ∧
      (m ≤ |value a u| → |value a w| < |value a u|) := by
    intro a ha
    have eq : value a w = value a u - 2 * value a v := by
      unfold value
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [w]
      ring
    rw [eq]
    exact scalar_step m k _ _ hk hsmall (row_error a u v k m hm ha he)
  refine ⟨w, ⟨fun i => by dsimp [w]; omega, fun a ha => (step a ha).1⟩, ?_⟩
  intro i
  classical
  let a : ι → ℤ := fun j => if i = j then 1 else 0
  have ha : ternary a := by
    intro j
    dsimp [a]
    split <;> simp
  have hr (x : ι → ℤ) : value a x = x i := by simp [value, a, ite_mul]
  have h := step a ha
  rw [hr, hr] at h
  have hs := h.1.size
  have hd := h.2
  have hp := hu i
  unfold m at hd
  omega

theorem shrink_aux (n : ℕ) (u : ι → ℤ) (hu : ∀ i, |u i| ≤ (n : ℤ)) :
    ∃ w, shrinks u w ∧ ∀ i, |w i| ≤ (radius ι : ℤ) := by
  induction n generalizing u with
  | zero =>
    exact ⟨u, shrinks_self u, fun i => (hu i).trans (by omega)⟩
  | succ n ih =>
    by_cases h : radius ι < n+1
    · obtain ⟨v, hv, hv'⟩ := shrink_once u n h hu
      obtain ⟨w, hw, hw'⟩ := ih v hv'
      exact ⟨w, shrinks_trans hv hw, hw'⟩
    · exact ⟨u, shrinks_self u, fun i => (hu i).trans (by omega)⟩

theorem compress (u : ι → ℤ) :
    ∃ w, shrinks u w ∧ ∀ i, |w i| ≤ (radius ι : ℤ) := by
  apply shrink_aux (∑ i, |u i|.toNat)
  intro i
  have h : |u i|.toNat ≤ ∑ j, |u j|.toNat :=
    single_le_sum (f := fun j => |u j|.toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

end OrderCollision
