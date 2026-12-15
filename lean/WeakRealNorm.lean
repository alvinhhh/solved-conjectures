import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeakReal
noncomputable section

def len (p : ℝ) (u v : ℕ) := ((u : ℝ)^p + (v : ℝ)^p) ^ p⁻¹

def weight (p : ℝ) (u v i j : ℕ) :=
  max (len p u v) (len p i j) - len p (min u i) (min v j)

variable {p : ℝ}

theorem power (hp : 1 < p) (u v : ℕ) :
    len p u v ^ p = (u : ℝ)^p + (v : ℝ)^p :=
  Real.rpow_inv_rpow (by positivity) (by linarith)

theorem nonneg (p : ℝ) (u v : ℕ) : 0 ≤ len p u v := by unfold len;positivity

theorem left_le (hp : 1 < p) (u v : ℕ) : (u : ℝ) ≤ len p u v := by
  rw [← Real.rpow_le_rpow_iff (by positivity) (nonneg p u v) (show 0 < p by linarith),power hp]
  exact le_add_of_nonneg_right (by positivity)

theorem mono (hp : 1 < p) {u v i j : ℕ} (h : u ≤ i) (k : v ≤ j) :
    len p u v ≤ len p i j := by
  unfold len
  have hp0 : 0 ≤ p := by linarith
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hp0)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast k) hp0)) (by positivity)

private theorem shift (hp : 1 < p) {x y d : ℝ} (hx : 0 ≤ x) (hy : x < y)
    (hd : 0 < d) : (x+d)^p + y^p < x^p + (y+d)^p := by
  let a := d / (y-x+d)
  let b := (y-x) / (y-x+d)
  have h : 0 < y-x+d := by linarith
  have ha : 0 < a := div_pos hd h
  have hb : 0 < b := div_pos (by linarith) h
  have e : a+b = 1 := by unfold a b;rw [← add_div];exact (div_eq_one_iff_eq h.ne').mpr (by ring)
  have t := (strictConvexOn_rpow hp).2 (show x ∈ Set.Ici 0 from hx)
    (show y+d ∈ Set.Ici 0 from show 0 ≤ y+d by linarith) (by linarith) ha hb e
  have s := (strictConvexOn_rpow hp).2 (show x ∈ Set.Ici 0 from hx)
    (show y+d ∈ Set.Ici 0 from show 0 ≤ y+d by linarith) (by linarith) hb ha (by linarith)
  simp only [smul_eq_mul] at t s
  have f : a*x+b*(y+d) = y := by unfold a b;field_simp;ring
  have g : b*x+a*(y+d) = x+d := by unfold a b;field_simp;ring
  rw [f] at t
  rw [g] at s
  nlinarith only [s,t,congrArg (· * x^p) e,congrArg (· * (y+d)^p) e]

theorem increment (hp : 1 < p) (u v d : ℕ) (hd : 0 < d) (hv : 0 < v) :
    len p (u+d) v < len p u v + d := by
  have hp0 : 0 < p := by linarith
  have hi : (u : ℝ) < len p u v := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (nonneg p u v) hp0,power hp]
    exact lt_add_of_pos_right _ (by positivity)
  have hs := shift hp (by positivity) hi (show (0:ℝ) < d by positivity)
  rw [power hp] at hs
  rw [← Real.rpow_lt_rpow_iff (nonneg p (u+d) v)
    (add_nonneg (nonneg p u v) (by positivity)) hp0,power hp,Nat.cast_add]
  linarith

theorem adjacent (hp : 1 < p) {a b : ℕ} (ha : 0 < a) (hab : a < b) (u v : ℕ)
    (hv : 0 < v) : weight p (u+b) v u (v+a) < b := by
  unfold weight
  rw [min_eq_right (by omega),min_eq_left (by omega),sub_lt_iff_lt_add,max_lt_iff]
  constructor
  · rw [add_comm (b : ℝ)];exact increment hp u v b (by omega) hv
  · have he : ∀ i j, len p i j = len p j i := by intro i j;unfold len;rw [add_comm]
    have ab : (a : ℝ) < b := by exact_mod_cast hab
    by_cases hu : 0 < u
    · have t := increment hp v u a ha hu
      rw [he v u,he (v+a) u] at t
      linarith
    have hy : u = 0 := by omega
    have e (k : ℕ) : len p u k = k := by
      rw [hy]
      simp [len, Real.zero_rpow (show p ≠ 0 by linarith),
        Real.rpow_rpow_inv (Nat.cast_nonneg (α := ℝ) k) (show p ≠ 0 by linarith)]
    rw [e,e,Nat.cast_add]
    linarith

end
end WeakReal
