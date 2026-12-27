import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A simultaneous approximation with an integral error bound. -/

namespace OrderCollision

def digit (b : ℕ) (m u : ℤ) : ℤ :=
  (b * u / m) % b

def turns (b : ℕ) (m u : ℤ) : ℤ :=
  (b * u / m) / b

theorem reconstruction (b : ℕ) (m u : ℤ) :
    (b : ℤ) * u = m * (digit b m u + b * turns b m u) + (b * u) % m := by
  unfold digit turns
  rw [Int.emod_add_mul_ediv, add_comm, Int.emod_add_mul_ediv]

def bucket (b : ℕ) (hb : 0 < b) (m u : ℤ) : Fin b :=
  ⟨(digit b m u).toNat, by
    have h : (0 : ℤ) < b := by omega
    have lt : digit b m u < (b : ℤ) := Int.emod_lt_of_pos _ h
    omega⟩

theorem same_digit (b : ℕ) (hb : 0 < b) (m u v : ℤ)
    (h : bucket b hb m u = bucket b hb m v) : digit b m u = digit b m v := by
  have hp : (0 : ℤ) < b := by omega
  have hu : 0 ≤ digit b m u := Int.emod_nonneg _ hp.ne'
  have hv : 0 ≤ digit b m v := Int.emod_nonneg _ hp.ne'
  have hh : (digit b m u).toNat = (digit b m v).toNat := congrArg Fin.val h
  omega

theorem bucket_error (b : ℕ) (hb : 0 < b) (m u v : ℤ) (hm : 0 < m)
    (h : bucket b hb m u = bucket b hb m v) :
    |(b : ℤ) * ((u - v) - m * (turns b m u - turns b m v))| < m := by
  have eq : (b : ℤ) * ((u - v) - m * (turns b m u - turns b m v)) =
      (b * u) % m - (b * v) % m := by
    have hu := reconstruction b m u
    rw [same_digit b hb m u v h] at hu
    linear_combination hu - reconstruction b m v
  rw [eq, abs_lt]
  have h₁ := Int.emod_nonneg ((b : ℤ) * u) hm.ne'
  have h₂ := Int.emod_nonneg ((b : ℤ) * v) hm.ne'
  have h₃ := Int.emod_lt_of_pos ((b : ℤ) * u) hm
  have h₄ := Int.emod_lt_of_pos ((b : ℤ) * v) hm
  omega

theorem ordered_repeat {α : Type} [Fintype α] {n : ℕ} (f : Fin (n+1) → α)
    (hn : Fintype.card α = n) : ∃ i j, j < i ∧ f i = f j := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hn])
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j, i, h, he.symm⟩
  · exact ⟨i, j, h, he⟩

theorem approximate {ι : Type} [Fintype ι] (u : ι → ℤ) (m : ℤ) (hm : 0 < m)
    (b : ℕ) (hb : 0 < b) :
    ∃ (k : ℤ) (v : ι → ℤ), 0 < k ∧ k ≤ ((b ^ Fintype.card ι : ℕ) : ℤ) ∧
      ∀ i, |(b : ℤ) * (k * u i - m * v i)| < m := by
  classical
  let f : Fin (b ^ Fintype.card ι + 1) → ι → Fin b :=
    fun j i => bucket b hb m (j.val * u i)
  obtain ⟨p,q,hpq,he⟩ := ordered_repeat f (by rw [Fintype.card_fun, Fintype.card_fin])
  have hq : q.val < p.val := hpq
  have hp := p.isLt
  refine ⟨(p.val : ℤ) - q.val, fun i =>
    turns b m (p.val * u i) - turns b m (q.val * u i), by omega, by omega, ?_⟩
  intro i
  rw [sub_mul]
  exact bucket_error b hb m _ _ hm (congrFun he i)

end OrderCollision
