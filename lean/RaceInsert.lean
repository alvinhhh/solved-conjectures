import Init.Grind.Ordered.Rat

set_option autoImplicit false
set_option warningAsError true

namespace RaceInsert

/-- Conditional probability that the inserted item survives the first k draws. -/
def survival (r : Nat → Rat) (a : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => survival r a k * r k / (a + r k)

/-- Insertion at position k + 1, indexed by the number of old items before it. -/
def q (r : Nat → Rat) (a : Rat) (k : Nat) : Rat :=
  survival r a k * a / (a + r k)

/-- Total probability of insertion in the first k positions. -/
def mass (r : Nat → Rat) (a : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => mass r a k + q r a k

/-- Residual mass with a common uniform threshold on the survival probabilities. -/
def H (r : Nat → Rat) (a u : Rat) : Nat → Rat
  | 0 => a + r 0
  | k + 1 => if u < survival r a (k + 1) then a + r (k + 1) else r k

variable {r s : Nat → Rat} {a u v : Rat}

private theorem denomPos (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    0 < a + r k := by
  have h := hr k
  grind

theorem survival_nonneg (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    0 ≤ survival r a k := by
  induction k with
  | zero =>
    change (0 : Rat) ≤ 1
    grind
  | succ k ih =>
    rw [survival]
    exact Rat.mul_nonneg (Rat.mul_nonneg ih (hr k))
      (Rat.le_of_lt (Rat.inv_pos.mpr (denomPos ha hr k)))

theorem q_nonneg (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    0 ≤ q r a k :=
  Rat.mul_nonneg (Rat.mul_nonneg (survival_nonneg ha hr k) (Rat.le_of_lt ha))
    (Rat.le_of_lt (Rat.inv_pos.mpr (denomPos ha hr k)))

private theorem cancelPos {x y d : Rat} (hd : 0 < d) (he : x * d = y * d) :
    x = y := by
  have hl : x ≤ y := Rat.le_of_mul_le_mul_right (by grind) hd
  have hu : y ≤ x := Rat.le_of_mul_le_mul_right (by grind) hd
  grind

/-- At each draw the surviving mass splits into insertion and further survival. -/
theorem countdown (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    q r a k + survival r a (k + 1) = survival r a k := by
  have hd := denomPos ha hr k
  have hq : q r a k * (a + r k) = survival r a k * a :=
    Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have ht : survival r a (k + 1) * (a + r k) = survival r a k * r k := by
    rw [survival]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hd)
  refine cancelPos hd ?_
  grind

theorem survival_decreases (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    survival r a (k + 1) ≤ survival r a k := by
  have h := countdown ha hr k
  have hq := q_nonneg ha hr k
  grind

theorem mass_add_survival (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (k : Nat) :
    mass r a k + survival r a k = 1 := by
  induction k with
  | zero =>
    change (0 : Rat) + 1 = 1
    grind
  | succ k ih =>
    rw [mass]
    have h := countdown ha hr k
    grind

theorem survival_terminal (ha : 0 < a) {n : Nat} (hn : r n = 0) :
    survival r a (n + 1) = 0 := by
  have hd : 0 < a + r n := by grind
  rw [survival]
  refine cancelPos hd ?_
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  grind

theorem sum_to_one (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) {n : Nat} (hn : r n = 0) :
    mass r a (n + 1) = 1 := by
  have h := mass_add_survival ha hr (n + 1)
  rw [survival_terminal ha hn] at h
  grind

/-- Compare one survival step by clearing both positive denominators. -/
private theorem stepMono {b c x y : Rat} (ha : 0 < a) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hc : 0 ≤ c) (hbc : b ≤ c) :
    b * x / (a + x) ≤ c * y / (a + y) := by
  have dx : 0 < a + x := by grind
  have dy : 0 < a + y := by grind
  have ex : b * x / (a + x) * (a + x) = b * x :=
    Rat.div_mul_cancel (Rat.ne_of_gt dx)
  have ey : c * y / (a + y) * (a + y) = c * y :=
    Rat.div_mul_cancel (Rat.ne_of_gt dy)
  have h₁ := Rat.mul_le_mul_of_nonneg_right hbc (Rat.mul_nonneg hx (Rat.le_of_lt dy))
  have h₂ := Rat.mul_le_mul_of_nonneg_left hxy (Rat.mul_nonneg hc (Rat.le_of_lt ha))
  refine Rat.le_of_mul_le_mul_right ?_ dy
  refine Rat.le_of_mul_le_mul_right ?_ dx
  calc
    b * x / (a + x) * (a + y) * (a + x)
        = b * x / (a + x) * (a + x) * (a + y) := by grind
    _ = b * x * (a + y) := by rw [ex]
    _ ≤ c * y * (a + x) := by grind
    _ = c * y / (a + y) * (a + y) * (a + x) := by rw [ey]

theorem survival_mono (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (k : Nat) : survival r a k ≤ survival s a k := by
  have hs : ∀ i, 0 ≤ s i := by
    intro i
    have h := hr i
    have h' := hrs i
    grind
  induction k with
  | zero =>
    change (1 : Rat) ≤ 1
    grind
  | succ k ih =>
    simp only [survival]
    exact stepMono ha (hr k) (hrs k) (survival_nonneg ha hs k) ih

/-- A larger path and a smaller tail threshold give a larger output path.
    Only the smaller path needs the bound on its single-step drops. -/
theorem H_mono (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hdrop : ∀ i, r i - r (i + 1) ≤ a) (hvu : v ≤ u) (k : Nat) :
    H r a u k ≤ H s a v k := by
  cases k with
  | zero =>
    have h := hrs 0
    simp only [H]
    grind
  | succ k =>
    have ht := survival_mono ha hr hrs (k + 1)
    have hp := hrs k
    have hn := hrs (k + 1)
    have hd := hdrop k
    simp only [H]
    split <;> split <;> grind

/-- Reflecting the uniform gives the increasing inverse-CDF convention. -/
theorem H_cdf_mono (ha : 0 < a) (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hdrop : ∀ i, r i - r (i + 1) ≤ a) (huv : u ≤ v) (k : Nat) :
    H r a (1 - u) k ≤ H s a (1 - v) k :=
  H_mono ha hr hrs hdrop (by grind) k

theorem H_terminal (ha : 0 < a) {n : Nat} (hn : r n = 0) (hu : 0 ≤ u) :
    H r a u (n + 1) = 0 := by
  rw [H, survival_terminal ha hn, hn]
  grind


end RaceInsert
