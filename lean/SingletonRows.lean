import SingletonRay
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {ι : Type*}

def lift (S : Finset ι) : Finset (Option ι) := S.map Function.Embedding.some

def extend (x : ι → ℝ) (v : ℝ) : Option ι → ℝ
  | none => v
  | some i => x i

theorem lift_sum (w : Option ι → ℝ) (S : Finset ι) :
    wt w (lift S) = wt (fun i => w (some i)) S := by
  simp [lift, wt, sum_map]

theorem fresh (S : Finset ι) : (none : Option ι) ∉ lift S := by
  simp [lift, Finset.mem_map]

variable [DecidableEq ι]

theorem row_zero {x : ι → ℝ} {z : Option ι → ℝ}
    (hz : ∀ S, wt (extend x (-1)) S = 0 → wt z S = 0)
    (S : Finset ι) (hx : wt x S = 0 ∨ wt x S = 1) :
    wt (fun i => z (some i)) S = -(z none) * wt x S := by
  have he : wt (extend x (-1)) (lift S) = wt x S := lift_sum _ _
  rw [← lift_sum]
  rcases hx with h | h
  · rw [hz _ (he.trans h), h, mul_zero]
  · have ha : wt (extend x (-1)) (insert none (lift S)) = 0 := by
      rw [wt, sum_insert (fresh S)]
      change -1 + wt (extend x (-1)) (lift S) = 0
      rw [he, h, neg_add_cancel]
    have hh := hz _ ha
    rw [wt, sum_insert (fresh S)] at hh
    rw [h, mul_one]
    unfold wt
    linarith only [hh]

/-- The binary right hand side is encoded by including the extra coordinate
    precisely in rows whose original weight is one. -/
theorem row_pins {ρ : Type*} (A : ρ → Finset ι) (x : ι → ℝ)
    (hx : ∀ r, wt x (A r) = 0 ∨ wt x (A r) = 1)
    (hinj : ∀ w : ι → ℝ, (∀ r, wt w (A r) = 0) → ∀ j, w j = 0) :
    Pins (extend x (-1)) none := by
  intro z hz i
  have hk (r : ρ) : wt (fun j => z (some j) + z none * x j) (A r) = 0 := by
    have hu := row_zero hz (A r) (hx r)
    unfold wt at hu ⊢
    rw [sum_add_distrib, ← mul_sum]
    linarith only [hu]
  cases i with
  | none => simp [extend]
  | some i =>
    have hi := hinj _ hk i
    change z (some i) = -(z none) * x i
    linarith only [hi]

theorem realize [Fintype ι] {x : ι → ℝ} (hp : Pins (extend x (-1)) none) :
    ∃ f : Finset (Option ι) → ℝ, Poly f ∧ Extreme f ∧ Reduced f none ∧
      f {none} = 1 ∧ ∀ i, f {some i} = |x i| :=
  ⟨rank (extend x (-1)), rank_poly _, extreme_rank (a := none) rfl hp,
    reduced_rank rfl hp, marker rfl,
    fun i => singleton_rank (a := none) (x := extend x (-1)) rfl hp (some i)⟩

#print axioms lift
#print axioms extend
#print axioms lift_sum
#print axioms fresh
#print axioms row_zero
#print axioms row_pins
#print axioms realize
end SingletonRatio
