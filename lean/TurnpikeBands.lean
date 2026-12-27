import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ServiceTurnpike

/-- Sufficient fresh count at level `l`, with `H` the holding cutoff. -/
def fresh (m H l : ℕ) : ℕ := H + 3 * m * (m - l)

/-- The first count at which a stop is allowed, counting upwards. -/
def band (m H l : ℕ) : ℕ := fresh m H (l+1) + m

variable {m H l j n s : ℕ}

theorem fresh_step (H : ℕ) (hl : l < m) :
    fresh m H l = band m H l + 2*m := by
  have e : m-l = m-(l+1)+1 := by omega
  unfold band fresh
  rw [e, Nat.mul_add, Nat.mul_one]
  omega

theorem fresh_anti (m H : ℕ) (h : l ≤ j) : fresh m H j ≤ fresh m H l :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)) _

theorem band_anti (m H : ℕ) (h : l ≤ j) : band m H j ≤ band m H l :=
  Nat.add_le_add_right (fresh_anti m H (Nat.succ_le_succ h)) m

theorem reserve_size (hl : l < m) (hs : s < band m H l + m)
    (hn : fresh m H l ≤ n) : s + m + 1 ≤ n := by
  rw [fresh_step H hl] at hn
  omega

theorem reserve_after {used : ℕ} (h : l < j) (hs : band m H l ≤ s)
    (hu : used < m) : fresh m H j + 1 ≤ s - used := by
  have ha : fresh m H j ≤ fresh m H (l+1) := fresh_anti m H h
  unfold band at hs
  omega

theorem surprise (h : l < j) (hj : j < m) :
    band m H j + m < band m H l := by
  have ha : fresh m H j ≤ fresh m H (l+1) := fresh_anti m H h
  rw [fresh_step H hj] at ha
  change _ < fresh m H (l+1) + m
  omega

/-- Expected value after a batch of independent tests, with `p` the short probability. -/
def batch (p : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | r+1 => fun i => p * batch p v r i + (1-p) * batch p v r (i+1)

/-- `M n l` prices a stop with `n` untested jobs and `l` long results.
At terminal levels `z l` is the rounding cost when no tests remain.
Values strictly below an active band are unused. -/
def relax (m H : ℕ) (p : ℝ) (M : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i < m then M 0 i else z i
  | r+1 => fun i =>
    let c := p * relax m H p M z r i + (1-p) * relax m H p M z r (i+1)
    if i < m then
      if r+1 ≤ band m H i then M (r+1) i
      else if r+1 < band m H i + m then min (M (r+1) i) c else c
    else c

variable {p : ℝ} {M : ℕ → ℕ → ℝ} {z : ℕ → ℝ}

local notation "R" => relax m H p M z

theorem stop_bound (hl : l < m) (hn : n < band m H l + m) :
    R n l ≤ M n l := by
  cases n with
  | zero => simp only [relax, ite_eq_left hl, le_refl]
  | succ r =>
    rw [relax]
    dsimp only
    rw [ite_eq_left hl]
    split
    · exact le_rfl
    · exact min_le_left _ _

theorem reveal_bound (h : m ≤ l ∨ band m H l ≤ n) :
    R (n+1) l ≤ p * R n l + (1-p) * R n (l+1) := by
  rw [relax]
  dsimp only
  split
  · rw [ite_eq_right (show ¬ n+1 ≤ band m H l by omega)]
    split
    · exact min_le_right _ _
    · exact le_rfl
  · exact le_rfl

theorem forced (h : m ≤ l ∨ band m H l + m ≤ n+1) :
    R (n+1) l = p * R n l + (1-p) * R n (l+1) := by
  rw [relax]
  dsimp only
  split
  · rw [ite_eq_right (show ¬ n+1 ≤ band m H l by omega),
      ite_eq_right (show ¬ n+1 < band m H l + m by omega)]
  · rfl

/-- A slot can reveal several results together. Every prescribed batch that
cannot jump below the band gives an upper bound on the relaxed value. -/
theorem lower_batch (hp : 0 ≤ p) (hp' : p ≤ 1) (r : ℕ)
    (h : m ≤ l ∨ band m H l ≤ n) :
    R (n+r) l ≤ batch p (R n) r l := by
  induction r generalizing l with
  | zero => exact le_rfl
  | succ r ih =>
    have hj : band m H (l+1) ≤ band m H l := band_anti m H (Nat.le_succ l)
    rw [Nat.add_succ, batch]
    refine (reveal_bound (by omega)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) hp)
      (mul_le_mul_of_nonneg_left (ih (l := l+1) (by omega)) (sub_nonneg.mpr hp'))

/-- Beyond the band all tests in the batch are mandatory. -/
theorem forced_batch (r : ℕ) (h : m ≤ l ∨ band m H l + m ≤ n+1) :
    R (n+r) l = batch p (R n) r l := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih =>
    have hj : band m H (l+1) ≤ band m H l := band_anti m H (Nat.le_succ l)
    rw [Nat.add_succ, batch, forced (by omega), ih h, ih (l := l+1) (by omega)]

#print axioms fresh
#print axioms band
#print axioms fresh_step
#print axioms fresh_anti
#print axioms band_anti
#print axioms reserve_size
#print axioms reserve_after
#print axioms surprise
#print axioms batch
#print axioms relax
#print axioms stop_bound
#print axioms reveal_bound
#print axioms forced
#print axioms lower_batch
#print axioms forced_batch

end ServiceTurnpike
