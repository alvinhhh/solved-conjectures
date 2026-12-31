import Init.Grind.Ordered.Rat

set_option autoImplicit false
set_option warningAsError true

namespace RaceTripleCore

/- Arithmetic for (3), (5) and (6). All rates and test values are rational.
   The aggregated sums in the rank steps are inputs. No probabilistic
   interpretation of the entries is required for the cancellation. -/

/-- The numerator decreases and the denominator increases when the slower
    rate increases. This applies to either line of the recursion for G. -/
theorem compareQuotients {m n u v : Rat} (hu : 0 < u) (huv : u ≤ v)
    (hn : 0 ≤ n) (hm : n ≤ m) :
    0 ≤ n/v ∧ n/v ≤ m/u ∧ (n < m → n/v < m/u) := by
  have hv : 0 < v := by grind
  have h : 0 ≤ n/v := Rat.mul_nonneg hn (Rat.le_of_lt (Rat.inv_pos.mpr hv))
  have e : n/v*v = n := Rat.div_mul_cancel (Rat.ne_of_gt hv)
  have f : m/u*u = m := Rat.div_mul_cancel (Rat.ne_of_gt hu)
  have g := Rat.mul_le_mul_of_nonneg_left huv h
  refine ⟨h, Rat.le_of_mul_le_mul_right (by grind) hu, ?_⟩
  intro hmn
  by_cases hlt : n/v < m/u
  · exact hlt
  have hle : m/u ≤ n/v := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hu)
  grind

/-- Rank one in a common race. The test expectations after deleting the
    slow, middle and fast labels are s, t and w respectively. -/
theorem firstRank {s t w l : Rat} (hl : 0 < l) (hst : s ≤ t) (htw : t ≤ w) :
    0 ≤ (w-t)/l ∧ (w-t)/l ≤ (w-s)/l ∧ (s < t → (w-t)/l < (w-s)/l) := by
  have h := compareQuotients (u := l) (v := l) (m := w-s) (n := w-t)
    hl (by grind) (by grind) (by grind)
  exact ⟨h.1, h.2.1, fun e => h.2.2 (by grind)⟩

/-- In the shared race, p and q aggregate the first labels outside the
    triple. The two remaining terms use u = G(H;x,z) and v = G(H;y,z). -/
theorem nextRank {x y u v p q l : Rat} (hx : 0 < x) (hxy : x ≤ y)
    (hv : 0 ≤ v) (huv : v ≤ u) (hq : 0 ≤ q) (hp : q ≤ p) (hl : 0 < l) :
    0 ≤ (q+x*v)/l ∧ (q+x*v)/l ≤ (p+y*u)/l ∧
    (x < y → 0 < u → (q+x*v)/l < (p+y*u)/l) := by
  have h := Rat.mul_nonneg (Rat.le_of_lt hx) hv
  have h1 := Rat.mul_le_mul_of_nonneg_left huv (Rat.le_of_lt hx)
  have h2 := Rat.mul_le_mul_of_nonneg_right hxy (show 0 ≤ u by grind)
  have cmp := compareQuotients (u := l) (v := l) (m := p+y*u) (n := q+x*v)
    hl (by grind) (by grind) (by grind)
  refine ⟨cmp.1, cmp.2.1, ?_⟩
  intro hlt hu
  have hs := Rat.mul_lt_mul_of_pos_right hlt hu
  exact cmp.2.2 (by grind)

/- For labels of rates x ≤ y ≤ z use a,b,c for R(2,1), R(3,1), R(3,2)
   and d,e,f for the corresponding Q entries. -/

def pair (x y a d : Rat) : Rat := x*y*(x+y)*a*d

theorem pairTerms (x y a d : Rat) :
    x*(y*(-a))*(y*(-d)) + y*(x*a)*(x*d) = pair x y a d := by
  unfold pair
  grind

theorem pairNonneg {x y a d : Rat} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ pair x y a d :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt
    (Rat.mul_pos (Rat.mul_pos hx hy) (show 0 < x+y by grind))) ha) hd

theorem pairPos {x y a d : Rat} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hd : 0 < d) :
    0 < pair x y a d :=
  Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hx hy)
    (show 0 < x+y by grind)) ha) hd

def triple (x y z a b c d e f : Rat) : Rat :=
  x*y*z*(a*(e-f) + d*(b-c) + b*f + c*e)

/-- The six products from three distinct labels, with antisymmetry
    substituted before summing. -/
theorem sixTerms (x y z a b c d e f : Rat) :
    x*(y*(-a))*(z*(-e)) + x*(z*(-b))*(y*(-d)) +
    y*(x*a)*(z*(-f)) + y*(z*(-c))*(x*d) +
    z*(x*b)*(y*f) + z*(y*c)*(x*e) = triple x y z a b c d e f := by
  unfold triple
  grind

theorem tripleNonneg {x y z a b c d e f : Rat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hcb : c ≤ b) (hd : 0 ≤ d) (hf : 0 ≤ f) (hfe : f ≤ e) :
    0 ≤ triple x y z a b c d e f := by
  apply Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hx hy) hz))
  have h1 := Rat.mul_nonneg ha (show 0 ≤ e-f by grind)
  have h2 := Rat.mul_nonneg hd (show 0 ≤ b-c by grind)
  have h3 := Rat.mul_nonneg (show 0 ≤ b by grind) hf
  have h4 := Rat.mul_nonneg hc (show 0 ≤ e by grind)
  grind

def sign (x y a : Rat) : Prop := 0 ≤ a ∧ (x < y → 0 < a) ∧ (x = y → a = 0)

def ordered (x y z a b c : Rat) : Prop :=
  sign x y a ∧ sign x z b ∧ sign y z c ∧ c ≤ b

/-- Even the distinct-label contribution alone is positive for a
    nonconstant rate triple. The top tie uses the first difference term. -/
theorem triplePos {x y z a b c d e f : Rat} (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hxz : x < z) (hr : ordered x y z a b c) (hq : ordered x y z d e f) :
    0 < triple x y z a b c d e f := by
  have hy : 0 < y := by grind
  have hz : 0 < z := by grind
  apply Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hx hy) hz)
  have hb := hr.2.1.2.1 hxz
  have he := hq.2.1.2.1 hxz
  have hcb := hr.2.2.2
  have hfe := hq.2.2.2
  have h1 := Rat.mul_nonneg hr.1.1 (show 0 ≤ e-f by grind)
  have h2 := Rat.mul_nonneg hq.1.1 (show 0 ≤ b-c by grind)
  have h3 := Rat.mul_nonneg (Rat.le_of_lt hb) hq.2.2.1.1
  have h4 := Rat.mul_nonneg hr.2.2.1.1 (Rat.le_of_lt he)
  by_cases h : y < z
  · have hpos := Rat.mul_pos hb (hq.2.2.1.2.1 h)
    grind
  have ht := hq.2.2.1.2.2 (show y = z by grind)
  have hpos := Rat.mul_pos (hr.1.2.1 (show x < y by grind)) (show 0 < e-f by grind)
  grind

/-- The weighted product of the two vectors of row sums for three labels. -/
def flux (x y z a b c d e f : Rat) : Rat :=
  x*(y*(-a)+z*(-b))*(y*(-d)+z*(-e)) +
  y*(x*a+z*(-c))*(x*d+z*(-f)) +
  z*(x*b+y*c)*(x*e+y*f)

theorem decompose (x y z a b c d e f : Rat) :
    flux x y z a b c d e f =
      pair x y a d + pair x z b e + pair y z c f + triple x y z a b c d e f := by
  unfold flux
  rw [← pairTerms, ← pairTerms, ← pairTerms, ← sixTerms]
  grind

theorem fluxBounds {x y z a b c d e f : Rat} (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hr : ordered x y z a b c) (hq : ordered x y z d e f) :
    0 ≤ pair x y a d + pair x z b e + pair y z c f ∧
    pair x y a d + pair x z b e + pair y z c f ≤ flux x y z a b c d e f ∧
    (x < z → pair x y a d + pair x z b e + pair y z c f < flux x y z a b c d e f) ∧
    (flux x y z a b c d e f = 0 ↔ x = z) := by
  have hy : 0 < y := by grind
  have hz : 0 < z := by grind
  have p := pairNonneg hx hy hr.1.1 hq.1.1
  have q := pairNonneg hx hz hr.2.1.1 hq.2.1.1
  have r := pairNonneg hy hz hr.2.2.1.1 hq.2.2.1.1
  have t := tripleNonneg hx hy hz hr.1.1 hr.2.2.1.1 hr.2.2.2 hq.1.1 hq.2.2.1.1 hq.2.2.2
  have eq := decompose x y z a b c d e f
  have strict := fun h => triplePos hx hxy hyz h hr hq
  refine ⟨by grind, by grind, ?_, ?_, ?_⟩
  · intro h
    have hp := strict h
    grind
  · intro h
    by_cases hlt : x < z
    · have hp := strict hlt
      grind
    grind
  · intro h
    have ha := hr.1.2.2 (show x = y by grind)
    have hb := hr.2.1.2.2 h
    have hc := hr.2.2.1.2.2 (show y = z by grind)
    unfold flux
    rw [ha, hb, hc]
    grind


end RaceTripleCore
