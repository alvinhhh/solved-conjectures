import KZPattern
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth

def left (n i r : ℕ) : ℤ := 6 * ((n:ℤ)+4) + 1 + (6*i+r : ℕ)
def right (n k d : ℕ) : ℤ := -12 * ((n:ℤ)+4) - 1 - (12*k+d : ℕ)

def scale (n : ℕ) : ℝ := 1 / (108 * 2^(n+3))

def input (n i r : ℕ) : ℝ := 1/3 + scale n * cost i r
def output (n k d : ℕ) : ℝ := 1/3 - scale n * (score d * 2^k : ℕ)

def Word (n : ℕ) (x : ℤ) (v : ℝ) : Prop :=
  (x = 0 ∧ v = 0) ∨
  (∃ i r, i ≤ n+3 ∧ r < 6 ∧ x = left n i r ∧ v = input n i r) ∨
  (∃ k d, k ≤ n+2 ∧ used d ∧ x = right n k d ∧ v = output n k d)

variable {n q i r k d : ℕ} {x y z : ℤ} {u v w : ℝ}

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem small {m : ℕ} (hm : m ≤ 9 * 2^(n+3)) : scale n * (m:ℝ) ≤ 1/12 := by
  have h : (m:ℝ) ≤ 9 * 2^(n+3) := by exact_mod_cast hm
  rw [scale, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [h]

theorem Word.range (h : Word n x v) :
    -24 * ((n:ℤ)+4) < x ∧ x ≤ 12 * ((n:ℤ)+4) := by
  unfold Word left right used at h
  rcases h with h | ⟨i,r,h⟩ | ⟨k,d,h⟩ <;> omega

theorem Word.unique (h : Word n x u) (h' : Word n x v) : u = v := by
  unfold Word left right used at h h'
  rcases h with ⟨_,rfl⟩ | ⟨i,r,_,_,_,rfl⟩ | ⟨k,d,_,_,_,rfl⟩ <;>
    rcases h' with ⟨_,rfl⟩ | ⟨j,s,_,_,_,rfl⟩ | ⟨l,e,_,_,_,rfl⟩ <;>
    first | rfl | omega | congr 1 <;> omega

theorem Word.separate (hx : Word n x u) (hy : Word n y v) : x+y ≠ 1 := by
  unfold Word left right used at hx hy
  rcases hx with h | ⟨i,r,h⟩ | ⟨k,d,h⟩ <;>
    rcases hy with g | ⟨j,s,g⟩ | ⟨l,e,g⟩ <;> omega

theorem Word.bounded (h : Word n x u) (hx : x ≠ 0) : 1/4 ≤ u ∧ u ≤ 1/2 := by
  rcases h with ⟨he,_⟩ | ⟨i,r,hi,hr,_,rfl⟩ | ⟨k,d,hk,hd,_,rfl⟩
  · exact (hx he).elim
  · have hcost : cost i r ≤ 9*2^(n+3) :=
      Nat.mul_le_mul (le_trans (coeff_bounds hr).2 (by decide))
        (Nat.pow_le_pow_right (by decide) hi)
    have h0 := mul_nonneg (scale_pos n).le (Nat.cast_nonneg (α := ℝ) (cost i r))
    unfold input
    constructor <;> linarith only [h0, small hcost]
  · have ht : score d * 2^k ≤ 9*2^(n+3) :=
      Nat.mul_le_mul (score_le hd) (Nat.pow_le_pow_right (by decide) (by omega))
    have h0 := mul_nonneg (scale_pos n).le (Nat.cast_nonneg (α := ℝ) (score d * 2^k))
    unfold output
    constructor <;> linarith only [h0, small ht]

theorem Word.lift_eq (hq : 72*(n+4) ≤ q)
    (hx : Word n x u) (hy : Word n y v) (hz : Word n z w)
    (h : (x : ZMod q) + y + z = 1) : x+y+z = 1 := by
  have h1 := hx.range
  have h2 := hy.range
  have h3 := hz.range
  have hcast : ((x+y+z : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) := by push_cast; exact h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem Word.inject (hq : 72*(n+4) ≤ q)
    (hx : Word n x u) (hy : Word n y v) (h : (x : ZMod q) = y) : x = y := by
  have h1 := hx.range
  have h2 := hy.range
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

end CyclicGrowth

#print axioms CyclicGrowth.left
#print axioms CyclicGrowth.right
#print axioms CyclicGrowth.scale
#print axioms CyclicGrowth.input
#print axioms CyclicGrowth.output
#print axioms CyclicGrowth.Word
#print axioms CyclicGrowth.scale_pos
#print axioms CyclicGrowth.Word.range
#print axioms CyclicGrowth.Word.unique
#print axioms CyclicGrowth.Word.separate
#print axioms CyclicGrowth.Word.bounded
#print axioms CyclicGrowth.Word.lift_eq
#print axioms CyclicGrowth.Word.inject
