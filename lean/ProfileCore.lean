import Init.Grind.Ordered.Rat

set_option autoImplicit false
set_option warningAsError true

namespace ProfileCore

/- Finite atomic saddle for the profile functional. We use s = n+1,
   double the objective, and square the projection before normalizing.
   All three conventions avoid division except by the positive norm V. -/

/-- The positive exponent n+1 as a rational coefficient. -/
def slope : Nat → Rat
  | 0 => 1
  | n+1 => slope n + 1

private theorem slopeNonneg (n : Nat) : 0 ≤ slope n := by
  induction n with
  | zero => exact (show (0 : Rat) ≤ 1 by decide)
  | succ n ih => rw [slope]; grind

private theorem squareNonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have hx : 0 ≤ -x := by grind
  have e : -x * -x = x*x := by grind
  rw [← e]
  exact Rat.mul_nonneg hx hx

private theorem tangentStep {x y z m u : Rat} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (h : z*y + m*z*(x-y) ≤ u) :
    z*y*y + (m+1)*(z*y)*(x-y) ≤ u*x := by
  have hrem := Rat.mul_nonneg (Rat.mul_nonneg hm hz) (squareNonneg (x-y))
  calc
    _ ≤ (z*y*y + (m+1)*(z*y)*(x-y)) + m*z*((x-y)*(x-y)) := by grind
    _ = (z*y + m*z*(x-y))*x := by grind
    _ ≤ _ := Rat.mul_le_mul_of_nonneg_right h hx

/-- Exact supporting line for every positive integral power. -/
theorem powerTangent (n : Nat) {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^(n+1) + slope n * y^n * (x-y) ≤ x^(n+1) := by
  induction n with
  | zero => simp only [slope, Rat.pow_succ, Rat.pow_zero]; grind
  | succ n ih =>
    have hz : 0 ≤ y^n := Rat.pow_nonneg hy
    have hi : y^n*y + slope n*y^n*(x-y) ≤ x^(n+1) := by
      rw [← Rat.pow_succ]
      exact ih
    have h := tangentStep hx hz (slopeNonneg n) hi
    rw [slope, Rat.pow_succ y (n+1), Rat.pow_succ y n, Rat.pow_succ x (n+1)]
    exact h

private theorem powerMono (n : Nat) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ y]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left hxy (Rat.pow_nonneg (Rat.le_trans hx hxy)))

variable {ι : Type}

/-- Weighted inner product on a finite list of atoms. -/
def dot (r f g : ι → Rat) : List ι → Rat
  | [] => 0
  | i :: xs => r i * f i * g i + dot r f g xs

private theorem residual (xs : List ι) (r f g : ι → Rat)
    (hr : ∀ i, 0 ≤ r i) (t : Rat) :
    0 ≤ dot r g g xs - 2*t*dot r f g xs + t*t*dot r f f xs := by
  induction xs with
  | nil => simp only [dot]; grind
  | cons i xs ih =>
    have h := Rat.mul_nonneg (hr i) (squareNonneg (g i - t*f i))
    simp only [dot]
    calc
      0 ≤ r i * ((g i - t*f i)*(g i - t*f i)) +
          (dot r g g xs - 2*t*dot r f g xs + t*t*dot r f f xs) := by grind
      _ = _ := by grind

private theorem quotientBounds {v u z : Rat} (hv : 0 < v)
    (h : ∀ t : Rat, 0 ≤ z - 2*t*u + t*t*v) :
    0 ≤ u*u/v ∧ 2*u ≤ v + u*u/v ∧ u*u/v ≤ z := by
  have he : u/v*v = u := Rat.div_mul_cancel (Rat.ne_of_gt hv)
  have hq : u*u/v*v = u*u := Rat.div_mul_cancel (Rat.ne_of_gt hv)
  have hsplit : u*u/v = u/v*u := by
    rw [Rat.div_def, Rat.div_def]
    grind
  refine ⟨Rat.mul_nonneg (squareNonneg u) (Rat.le_of_lt (Rat.inv_pos.mpr hv)), ?_, ?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hv
    rw [Rat.add_mul, hq]
    have hs := squareNonneg (u-v)
    have e : v*v + u*u = 2*u*v + (u-v)*(u-v) := by grind
    rw [e]
    grind
  · have hh := h (u/v)
    rw [Rat.mul_assoc (u/v) (u/v), he] at hh
    rw [hsplit]
    have e : 2*(u/v)*u = u/v*u + u/v*u := by grind
    rw [e] at hh
    grind

/-- Squared projection onto f divided by its squared norm. The middle
    bound is the tangent at g=f. The last is weighted Cauchy-Schwarz. -/
theorem projectionBounds (xs : List ι) (r f g : ι → Rat)
    (hr : ∀ i, 0 ≤ r i) (hv : 0 < dot r f f xs) :
    let v := dot r f f xs
    let u := dot r f g xs
    0 ≤ u*u/v ∧ 2*u ≤ v + u*u/v ∧ u*u/v ≤ dot r g g xs :=
  quotientBounds hv (residual xs r f g hr)

private theorem cutoffAtom {r a f g k d : Rat} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hk : 0 < k) (hf : k*f = max (d-a) 0) :
    d*(r*1*g) ≤ r*a*g + k*(r*f*g) ∧ d*(r*1*f) = r*a*f + k*(r*f*f) := by
  have hcoef : d ≤ a + k*f := by
    rw [hf, Rat.max_def]
    split <;> grind
  constructor
  · calc
      _ = d*(r*g) := by grind
      _ ≤ (a+k*f)*(r*g) := Rat.mul_le_mul_of_nonneg_right hcoef (Rat.mul_nonneg hr hg)
      _ = _ := by grind
  · have hcases : k*f = 0 ∨ k*f = d-a := by
      rw [hf, Rat.max_def]
      split <;> grind
    cases hcases with
    | inl h =>
      have hzero : f = 0 := by
        calc
          _ = f*k/k := (Rat.mul_div_cancel (Rat.ne_of_gt hk)).symm
          _ = 0 := by rw [Rat.mul_comm f, h, Rat.div_def, Rat.zero_mul]
      rw [hzero]
      grind
    | inr h =>
      calc
        _ = (a+k*f)*(r*f) := by rw [h]; grind
        _ = _ := by grind

/-- Supporting hyperplane at the clipped density f. The second part
    records equality for the optimizer, including atoms at the cutoff. -/
theorem cutoff (xs : List ι) (r a f g : ι → Rat) {k d : Rat}
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, 0 ≤ g i)
    (hk : 0 < k) (hf : ∀ i, k*f i = max (d-a i) 0) :
    d * dot r (fun _ => 1) g xs ≤ dot r a g xs + k * dot r f g xs ∧
    d * dot r (fun _ => 1) f xs = dot r a f xs + k * dot r f f xs := by
  induction xs with
  | nil => simp only [dot]; constructor <;> grind
  | cons i xs ih =>
    obtain ⟨hi, ei⟩ := cutoffAtom (hr i) (hg i) hk (hf i)
    obtain ⟨ht, et⟩ := ih
    simp only [dot]
    constructor
    · calc
        _ = d*(r i*1*g i) + d*dot r (fun _ => 1) g xs := by grind
        _ ≤ (r i*a i*g i + k*(r i*f i*g i)) + (dot r a g xs + k*dot r f g xs) := by grind
        _ = _ := by grind
    · rw [Rat.mul_add d, ei, et]
      grind

private theorem scalarSaddle (n : Nat) {c v u q z x d : Rat}
    (hc : 0 ≤ c) (hv : 0 < v) (hq : 0 ≤ q)
    (ht : 2*u ≤ v+q) (hz : q ≤ z)
    (hd : d ≤ x + 4*slope n*c*v^n*u) :
    d - (4*slope n-2)*c*v^(n+1) ≤ x + 2*c*q^(n+1) ∧
    x + 2*c*q^(n+1) ≤ x + 2*c*z^(n+1) := by
  have hv' := Rat.le_of_lt hv
  have hc' : 0 ≤ 2*c := by grind
  have hpow := powerTangent n hq hv'
  have hcoef := Rat.mul_nonneg (slopeNonneg n) (show 0 ≤ v^n from Rat.pow_nonneg hv')
  have hlin := Rat.mul_le_mul_of_nonneg_left (show 2*u-2*v ≤ q-v by grind) hcoef
  have htangent : v^(n+1) + slope n*v^n*(2*u-2*v) ≤ q^(n+1) := by grind
  constructor
  · calc
      _ ≤ (x + 4*slope n*c*v^n*u) - (4*slope n-2)*c*v^(n+1) := by grind
      _ = x + 2*c*(v^(n+1) + slope n*v^n*(2*u-2*v)) := by rw [Rat.pow_succ]; grind
      _ ≤ _ := by
        have h := Rat.mul_le_mul_of_nonneg_left htangent hc'
        grind
  · have h := Rat.mul_le_mul_of_nonneg_left (powerMono (n+1) hq hz) hc'
    grind

/-- The threshold and normalization equations certify the finite saddle.
    The first identity evaluates the optimizer. The two inequalities
    sandwich the projected cost between that value and the full cost. -/
theorem finiteSaddle (n : Nat) (xs : List ι) (r a f g : ι → Rat) {k d c : Rat}
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, 0 ≤ g i)
    (hf : ∀ i, k*f i = max (d-a i) 0)
    (mf : dot r (fun _ => 1) f xs = 1) (mg : dot r (fun _ => 1) g xs = 1)
    (hv : 0 < dot r f f xs) (hc : 0 ≤ c) (hk : 0 < k)
    (he : k = 4*slope n*c*(dot r f f xs)^n) :
    let v := dot r f f xs
    let u := dot r f g xs
    let value := d - (4*slope n-2)*c*v^(n+1)
    dot r a f xs + 2*c*v^(n+1) = value ∧
    value ≤ dot r a g xs + 2*c*(u*u/v)^(n+1) ∧
    dot r a g xs + 2*c*(u*u/v)^(n+1) ≤ dot r a g xs + 2*c*(dot r g g xs)^(n+1) := by
  obtain ⟨hd, eq⟩ := cutoff xs r a f g hr hg hk hf
  rw [mg, Rat.mul_one, he] at hd
  rw [mf, Rat.mul_one, he] at eq
  obtain ⟨hq, ht, hz⟩ := projectionBounds xs r f g hr hv
  dsimp only
  refine ⟨?_, scalarSaddle n hc hv hq ht hz hd⟩
  rw [eq, Rat.pow_succ]
  grind


end ProfileCore
