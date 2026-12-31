import Init.Grind.Ordered.Rat

set_option warningAsError true
set_option autoImplicit false

namespace AdaptiveMix

/- Exact rational moment calculations for §4. The group sizes and block count
   enter as rational numbers. These lemmas concern the probability table and
   its conditional moments, independently of a realization by random subsets. -/

private theorem divNonneg {a d : Rat} (ha : 0 ≤ a) (hd : 0 < d) : 0 ≤ a / d :=
  Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hd))

private theorem cancelRight {a b d : Rat} (hd : 0 < d) (h : a * d = b * d) : a = b := by
  have e := congrArg (fun z : Rat => z / d) h
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hd)] using e

/-- Adjacent rounding between j and j+1 has the desired mean and variance. -/
theorem adjacent (j u : Rat) :
    (1-u)*j + u*(j+1) = j+u ∧
    (1-u)*(j-(j+u))^2 + u*(j+1-(j+u))^2 = u*(1-u) := by
  constructor <;> grind

def rate (s q u : Rat) : Rat := u*(1-u) / (s*q*(1-q))
def blend (t x : Rat) : Rat := (x-t)/(1-t)

/-- The bounds on u say the adjacent counts s*q-u and s*q-u+1
    lie in [0,s], with u in [0,1]. -/
theorem rateBounds {s q u : Rat} (hs : 1 < s) (hq : 0 < q) (hq' : q < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hl : u ≤ s*q) (hr : 1-u ≤ s*(1-q)) :
    0 ≤ rate s q u ∧ rate s q u < 1 := by
  have hs0 : 0 < s := by grind
  have hq0 : 0 < 1-q := by grind
  have hd := Rat.mul_pos (Rat.mul_pos hs0 hq) hq0
  unfold rate
  refine ⟨divNonneg (Rat.mul_nonneg hu (by grind)) hd, (Rat.div_lt_iff hd).mpr ?_⟩
  rw [Rat.one_mul]
  by_cases h : u < q
  · have e := Rat.mul_le_mul_of_nonneg_left hr hu
    have f := Rat.mul_lt_mul_of_pos_right h (Rat.mul_pos hs0 hq0)
    have g : q*(s*(1-q)) = s*q*(1-q) := by grind
    grind
  by_cases h' : q < u
  · have e := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-u by grind)
    have f := Rat.mul_lt_mul_of_pos_left (show 1-u < 1-q by grind) (Rat.mul_pos hs0 hq)
    grind
  have e : u = q := by grind
  rw [e]
  have f := Rat.mul_lt_mul_of_pos_right hs (Rat.mul_pos hq hq0)
  rw [Rat.one_mul, ← Rat.mul_assoc] at f
  exact f

theorem commonRate {a b : Rat} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) :
    0 ≤ max a b ∧ max a b < 1 ∧ a ≤ max a b ∧ b ≤ max a b := by
  rw [Rat.max_def]
  split <;> grind

theorem blendBounds {t x : Rat} (ht : t ≤ x) (hx : x < 1) :
    0 ≤ blend t x ∧ blend t x < 1 := by
  have hd : 0 < 1-t := by grind
  exact ⟨divNonneg (by grind) hd, (Rat.div_lt_iff hd).mpr (by grind)⟩

private theorem varianceAlgebra {t l v y x : Rat} (ht : t*v = y)
    (hl : l*(1-t) = x-t) : (1-l)*y + l*v = x*v := by
  calc
    _ = (t + l*(1-t))*v := by rw [← ht]; grind
    _ = x*v := by rw [hl]; grind

/-- The two count laws have the same mean, so the variance mixes linearly. -/
theorem countMoments {s q u x : Rat} (hd : 0 < s*q*(1-q)) (ht : rate s q u < 1) :
    let l := blend (rate s q u) x
    (1-l)*(s*q) + l*(s*q) = s*q ∧
    (1-l)*(u*(1-u)) + l*(s*q*(1-q)) = x*(s*q*(1-q)) := by
  dsimp only
  refine ⟨by grind, varianceAlgebra (t := rate s q u) ?_ ?_⟩
  · exact Rat.div_mul_cancel (Rat.ne_of_gt hd)
  · exact Rat.div_mul_cancel (show 1-rate s q u ≠ 0 by grind)

def mainPair (s q x : Rat) : Rat := q^2 - (1-x)*q*(1-q)/(s-1)

/-- For a uniform subset conditional on count J, the ordered distinct pair
    probability times s*(s-1) equals E[J*(J-1)] = Var J + (E J)^2 - E J. -/
theorem factorialMoment {s : Rat} (hs : 1 < s) (q x : Rat) :
    mainPair s q x * (s*(s-1)) = x*(s*q*(1-q)) + (s*q)^2 - s*q := by
  unfold mainPair
  calc
    _ = q^2*(s*(s-1)) - s*((1-x)*q*(1-q)/(s-1)*(s-1)) := by grind
    _ = _ := by rw [Rat.div_mul_cancel (show s-1 ≠ 0 by grind)]; grind

def b (k x : Rat) : Rat := (1-x)/(k-x)
def w (k q x : Rat) : Rat := b k x * q * (1-q)
def emptyMass (n k q x : Rat) : Rat := b k x * (1-q^2) - w k q x * n/k

theorem balance {k x : Rat} (hk : 1 < k) (hx : x < 1) :
    b k x * (k-1) = (1-b k x)*(1-x) := by
  have h : b k x * (k-x) = 1-x := Rat.div_mul_cancel (by grind)
  grind

theorem weightsSum {n r k m : Rat} (hk : 1 < k) (hn : n = r*k+m) (q x : Rat) :
    (1-b k x) + r*w k q x + w k q x*m/k + b k x*q^2 + emptyMass n k q x = 1 := by
  unfold emptyMass
  apply cancelRight (show 0 < k by grind)
  rw [Rat.one_mul]
  simp only [Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.div_mul_cancel (show k ≠ 0 by grind)]
  rw [hn]
  grind

/-- Nonnegative entries of the table, with the stronger lower bound w
    on the empty outcome that follows from n*q ≤ k. -/
theorem weightsNonneg {n k m q x : Rat} (hk : 1 < k) (hm : k ≤ m)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : x < 1) (hn : n*q ≤ k) :
    0 ≤ 1-b k x ∧ 0 ≤ w k q x ∧ 0 ≤ w k q x*m/k ∧
    0 ≤ b k x*q^2 ∧ 0 ≤ emptyMass n k q x ∧ w k q x ≤ emptyMass n k q x := by
  have hk0 : 0 < k := by grind
  have hd : 0 < k-x := by grind
  have hb : 0 ≤ b k x := divNonneg (by grind) hd
  have hb' : b k x < 1 := (Rat.div_lt_iff hd).mpr (by grind)
  have hc : 0 ≤ 1-q := by grind
  have hw : 0 ≤ w k q x := Rat.mul_nonneg (Rat.mul_nonneg hb hq) hc
  have he : w k q x ≤ emptyMass n k q x := by
    apply Rat.le_of_mul_le_mul_right _ hk0
    have h := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg hb hc)
    unfold emptyMass w
    calc
      _ = b k x * (1-q^2)*k - b k x*(1-q)*k := by grind
      _ ≤ b k x * (1-q^2)*k - b k x*(1-q)*(n*q) := by grind
      _ = _ := by
        simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul,
          Rat.div_mul_cancel (Rat.ne_of_gt hk0)]
        grind
  exact ⟨by grind, hw, divNonneg (Rat.mul_nonneg hw (by grind)) hk0,
    Rat.mul_nonneg hb (Rat.pow_nonneg hq), Rat.le_trans hw he, he⟩

/-- The K-subset branch of the remainder contributes w per element. -/
theorem remainderSingle {k m : Rat} (hk : 1 < k) (hm : k ≤ m) (q x : Rat) :
    w k q x*m/k * (k/m) = w k q x := by
  apply cancelRight (show 0 < m by grind)
  rw [Rat.mul_assoc, Rat.div_mul_cancel (show m ≠ 0 by grind),
    Rat.div_mul_cancel (show k ≠ 0 by grind)]

theorem marginal (k q x : Rat) :
    (1-b k x)*q + w k q x + b k x*q^2 = q := by
  unfold w
  grind

theorem crossPair (k q x : Rat) : (1-b k x)*q^2 + b k x*q^2 = q^2 := by
  grind

private theorem withinAlgebra {c k x : Rat} (h : c*(k-1) = (1-c)*(1-x)) (q d : Rat) :
    (1-c)*(q^2-(1-x)*q*(1-q)*d) + c*q*(1-q)*((k-1)*d) + c*q^2 = q^2 := by
  calc
    _ = q^2 + (c*(k-1) - (1-c)*(1-x))*q*(1-q)*d := by grind
    _ = _ := by rw [h]; grind

/-- The block-only contribution for a group of size s cancels the
    deficit in the main pair probability. -/
theorem withinPair {k x : Rat} (hk : 1 < k) (hx : x < 1) (s q : Rat) :
    (1-b k x)*mainPair s q x + w k q x*((k-1)/(s-1)) + b k x*q^2 = q^2 := by
  exact withinAlgebra (balance hk hx) q (s-1)⁻¹

theorem specialPair {k x : Rat} (hk : 1 < k) (hx : x < 1) (q : Rat) :
    (1-b k x)*mainPair k q x + w k q x + b k x*q^2 = q^2 := by
  have h := withinPair hk hx k q
  rw [Rat.div_def (k-1), Rat.mul_inv_cancel _ (show k-1 ≠ 0 by grind), Rat.mul_one] at h
  exact h

theorem remainderPair {k m x : Rat} (hk : 1 < k) (hm : k ≤ m) (hx : x < 1) (q : Rat) :
    (1-b k x)*mainPair m q x + w k q x*m/k * (k/m * ((k-1)/(m-1))) +
      b k x*q^2 = q^2 := by
  rw [← Rat.mul_assoc (w k q x*m/k), remainderSingle hk hm]
  exact withinPair hk hx m q

/-- Independent retention with probability p/q adjusts both moments. -/
theorem thinning {q p z : Rat} (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ q) :
    (0 ≤ p/q ∧ p/q ≤ 1) ∧ (0 ≤ z/q ∧ z/q ≤ 1) ∧
    q*(p/q) = p ∧ q^2*(p/q)*(z/q) = p*z := by
  have single : ∀ a : Rat, 0 ≤ a → a ≤ q → (0 ≤ a/q ∧ a/q ≤ 1) ∧ q*(a/q) = a := by
    intro a ha ha'
    have h : a/q*q = a := Rat.div_mul_cancel (Rat.ne_of_gt hq)
    refine ⟨⟨divNonneg ha hq, Rat.le_of_mul_le_mul_right ?_ hq⟩, ?_⟩
    · rw [h, Rat.one_mul]
      exact ha'
    · rw [Rat.mul_comm, h]
  obtain ⟨a, e⟩ := single p hp hp'
  obtain ⟨c, f⟩ := single z hz hz'
  refine ⟨a, c, e, ?_⟩
  calc
    _ = (q*(p/q))*(q*(z/q)) := by grind
    _ = _ := by rw [e, f]


end AdaptiveMix
