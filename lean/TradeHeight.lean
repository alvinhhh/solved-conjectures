import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace TradeHeight

variable {n b c d t l : ℤ}

/-- Quotient and grid remainder with a positive denominator. -/
theorem cell (x : ℤ) (hn : 0 < n) :
    x / n * n ≤ x ∧ x < (x / n + 1) * n := by
  have h := Int.emod_add_mul_ediv x n
  have h₀ := Int.emod_nonneg x hn.ne'
  have h₁ := Int.emod_lt_of_pos x hn
  constructor <;> linarith

/-- Find a fraction strictly inside (c/n, (c+b+1)/n) on one of two grids. -/
theorem grid (hb : 1 ≤ b) (hbc : b ≤ c) (hn : 2 * (c+b+1) < n) :
    ∃ t l : ℤ, 0 < t ∧ t*(b+1) < n ∧ t*c < l*n ∧ l*n < t*(c+b+1) := by
  let N := (n-1) / (b+1)
  obtain ⟨h₁, h₂⟩ := cell (n-1) (show 0 < b+1 by omega)
  change N * (b+1) ≤ n-1 at h₁
  change n-1 < (N+1) * (b+1) at h₂
  have hN : 3 ≤ N := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right (show N ≤ 2 by omega) (show 0 ≤ b+1 by omega)]
  let k := N*c / n
  obtain ⟨h₃,h₄⟩ := cell (N*c) (show 0 < n by omega)
  change k*n ≤ N*c at h₃
  change N*c < (k+1)*n at h₄
  by_cases hit : (k+1)*n < N*(c+b+1)
  · exact ⟨N,k+1,by omega,by omega,h₄,hit⟩
  have hlarge : n < N*(c+b+1) := by
    nlinarith [mul_le_mul_of_nonneg_right hN (show 0 ≤ c by omega)]
  have hk : 1 ≤ k := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show k ≤ 0 by omega) (show 0 ≤ n by omega)]
  refine ⟨N-1,k,by omega,by linarith,?_,?_⟩
  · by_contra! bad
    have hcb : c ≤ b+1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hcb (show 0 ≤ N-1 by omega),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ n by omega)]
  · nlinarith [mul_le_mul_of_nonneg_right hN (show 0 ≤ b+1 by omega)]

/-- The four reduced numerators at height t sum to twice the volume. -/
def Two (n b c d t : ℤ) : Prop :=
  0 < t ∧ t < n ∧ t + t*b % n + t*c % n + t*d % n = 2*n

theorem reduce (x r q : ℤ) (he : x = r + q*n) (hr : 0 ≤ r) (hs : r < n) :
    x % n = r := by
  rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr hs]

theorem grid_residues (hb : 1 ≤ b) (ht : 0 < t) (hw : t*(b+1) < n)
    (hx : t*c < l*n) (hy : l*n < t*(c+b+1)) (hd : d = n-(c+b+1)) :
    Two n b c d t := by
  have hp : 0 < t*b := mul_pos ht (by omega)
  have hc : t*c % n = t*c-(l-1)*n := by
    apply reduce _ _ (l-1) (by ring) <;> linarith
  have hz : t*d % n = (l+1)*n-t*(c+b+1) := by
    apply reduce _ _ (t-l-1) (by rw [hd]; ring) <;> linarith
  refine ⟨ht,by linarith,?_⟩
  rw [hc,hz,Int.emod_eq_of_lt hp.le (by linarith)]
  ring

/-- Normalize the first projection to one and sort the other three numerators. -/
structure Generator (n b c d : ℤ) : Prop where
  volume : 4 ≤ n
  pos : 1 ≤ b
  bc : b ≤ c
  cd : c ≤ d
  top : d < n
  total : n ∣ 1+b+c+d
  regular : ∀ s : ℤ, 0 < s → s < n →
    0 < s*b % n ∧ 0 < s*c % n ∧ 0 < s*d % n

theorem first_two_or_one (g : Generator n b c d) :
    Two n b c d 1 ∨ 1+b+c+d = n := by
  obtain ⟨hn,hb,hbc,hcd,hd,⟨q,hq⟩,_⟩ := g
  have lo : 1 ≤ q := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega) (show q ≤ 0 by omega)]
  have hi : q ≤ 2 := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ q by omega) (show 0 ≤ n by omega)]
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · right; linarith
  · left
    refine ⟨by omega, by omega, ?_⟩
    simp only [one_mul, Int.emod_eq_of_lt (show 0 ≤ b by omega) (show b < n by omega),
      Int.emod_eq_of_lt (show 0 ≤ c by omega) (show c < n by omega),
      Int.emod_eq_of_lt (show 0 ≤ d by omega) hd]
    linarith

theorem early (g : Generator n b c d) :
    Two n b c d 1 ∨ Two n b c d 2 ∨ ∃ s : ℤ, Two n b c d s ∧ s*(b+1) < n := by
  rcases first_two_or_one g with h | h
  · exact Or.inl h
  right
  obtain ⟨hn,hb,hbc,hcd,hd,_,reg⟩ := g
  have notHalf : 2*d ≠ n := by
    intro he
    have hp := (reg 2 (by omega) (by omega)).2.2
    rw [he, Int.emod_self] at hp
    omega
  by_cases hsmall : 2*d < n
  · left
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.emod_eq_of_lt (show 0 ≤ 2*b by omega) (by omega),
      Int.emod_eq_of_lt (show 0 ≤ 2*c by omega) (by omega),
      Int.emod_eq_of_lt (show 0 ≤ 2*d by omega) hsmall]
    omega
  · right
    obtain ⟨s,m,hs,hw,hx,hy⟩ := grid hb hbc (show 2*(c+b+1) < n by omega)
    exact ⟨s,grid_residues hb hs hw hx hy (by omega),hw⟩

/-- Any lower bound H on the heights of all age-two classes satisfies this dichotomy. -/
theorem first_height (g : Generator n b c d) {H : ℤ}
    (least : ∀ s, Two n b c d s → H ≤ s) : H ≤ 2 ∨ H*(b+1) < n := by
  rcases early g with h | h | ⟨s,h,hs⟩
  · exact Or.inl ((least 1 h).trans (by decide))
  · exact Or.inl (least 2 h)
  · exact Or.inr (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (least s h) (by have := g.pos; omega)) hs)

/-- A congruence of small entries lifts to equality over the integers. -/
theorem lift_entry {H x y : ℤ} (hb : 1 ≤ b) (hw : H*(b+1) < n)
    (hx : |x| ≤ H) (hy : |y| ≤ H) (hmod : n ∣ y-b*x) : y = b*x := by
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have h₃ := mul_le_mul_of_nonneg_left h₁.1 (show 0 ≤ b by omega)
  have h₄ := mul_le_mul_of_nonneg_left h₁.2 (show 0 ≤ b by omega)
  rcases lt_trichotomy y (b*x) with h | h | h
  · have hd : n ∣ -(y-b*x) := by
      obtain ⟨q,hq⟩ := hmod
      exact ⟨-q,by rw [hq]; ring⟩
    have hn := Int.le_of_dvd (show 0 < -(y-b*x) by omega) hd
    linarith
  · exact h
  · have hn := Int.le_of_dvd (show 0 < y-b*x by omega) hmod
    linarith

abbrev Row := Fin 3 → ℤ

def det (X Y Z : Row) : ℤ :=
  X 0 * Y 1 * Z 2 + X 1 * Y 2 * Z 0 + X 2 * Y 0 * Z 1 -
  (X 0 * Y 2 * Z 1 + X 1 * Y 0 * Z 2 + X 2 * Y 1 * Z 0)

variable {X Y Z W : Row} {H : ℤ}

/-- Apply the height argument to a maximal row bound. -/
theorem height_le_two (g : Generator n b c d) (least : ∀ s, Two n b c d s → H ≤ s)
    (hx : ∀ j, |X j| ≤ H) (hy : ∀ j, |Y j| ≤ H)
    (cong : ∀ j, n ∣ Y j - b*X j) (indep : det X Y Z ≠ 0) : H ≤ 2 := by
  rcases first_height g least with h | hw
  · exact h
  · have prop : ∀ j, Y j = b*X j := fun j => lift_entry g.pos hw (hx j) (hy j) (cong j)
    exfalso
    apply indep
    unfold det
    rw [prop 0, prop 1, prop 2]
    ring

theorem product_bound {u v A B : ℤ} (hu : |u| ≤ A) (hv : |v| ≤ B) :
    |u*v| ≤ A*B := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg (show 0 ≤ A+u by omega) (show 0 ≤ B+v by omega),
      mul_nonneg (show 0 ≤ A-u by omega) (show 0 ≤ B-v by omega)]
  · linarith [mul_nonneg (show 0 ≤ A+u by omega) (show 0 ≤ B-v by omega),
      mul_nonneg (show 0 ≤ A-u by omega) (show 0 ≤ B+v by omega)]

theorem term_bound {u v w D : ℤ} (hu : |u| ≤ 2) (hv : |v| ≤ 2)
    (hw : |w| ≤ D) : |u*v*w| ≤ 4*D :=
  product_bound (show |u*v| ≤ 4 from product_bound hu hv) hw

/-- The six-term bound suffices for both volume cutoffs. -/
theorem det_bound {D : ℤ} (hx : ∀ j, |X j| ≤ 2) (hy : ∀ j, |Y j| ≤ 2)
    (hz : ∀ j, |Z j| ≤ D) : |det X Y Z| ≤ 24*D := by
  have h (i j k : Fin 3) := abs_le.mp (term_bound (hx i) (hy j) (hz k))
  unfold det
  have := h 0 1 2
  have := h 1 2 0
  have := h 2 0 1
  have := h 0 2 1
  have := h 1 0 2
  have := h 2 1 0
  exact abs_le.mpr (by constructor <;> linarith)

def Interior (n b c d : ℤ) : Prop :=
  ∃ s : ℤ, 0 < s ∧ s < n ∧ s + s*b % n + s*c % n + s*d % n = n

theorem four_generator (g : Generator 4 b c d) (interior : Interior 4 b c d) :
    b = 1 ∧ c = 1 ∧ d = 1 := by
  obtain ⟨s,hs,ht,he⟩ := interior
  obtain ⟨hb,hc,hd⟩ := g.regular s hs ht
  have hs₁ : s = 1 := by omega
  subst s
  obtain ⟨_,h₁,h₂,h₃,h₄,_,_⟩ := g
  simp only [one_mul] at he
  omega

theorem four_column {x y z w : ℤ} (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (hz : |z| ≤ 2) (hw : |w| ≤ 2) (sy : 4 ∣ y-x)
    (sw : 4 ∣ w-x) (zero : x+y+z+w = 0) : 2 ∣ x := by
  rw [abs_le] at hx hy hz hw
  by_contra h
  have ey : y = x := by omega
  have ew : w = x := by omega
  omega

/-- Subtract the first row from each of the other rows. At volume four
    the three resulting rows have factors 2, 4, 4 respectively. -/
theorem four_det (even : ∀ j, 2 ∣ X j) (sy : ∀ j, 4 ∣ Y j - X j)
    (sz : ∀ j, 4 ∣ Z j - X j) : 32 ∣ det X Y Z := by
  let U : Row := fun j => Y j - X j
  let V : Row := fun j => Z j - X j
  have eq : det X Y Z = det X U V := by
    unfold det U V
    ring
  have term (i j k : Fin 3) : 32 ∣ X i * U j * V k := by
    obtain ⟨a,ha⟩ := even i
    obtain ⟨b',hb⟩ := sy j
    obtain ⟨c',hc⟩ := sz k
    refine ⟨a*b'*c',?_⟩
    unfold U V
    rw [ha,hb,hc]
    ring
  rw [eq]
  unfold det
  have := term 0 1 2
  have := term 1 2 0
  have := term 2 0 1
  have := term 0 2 1
  have := term 1 0 2
  have := term 2 1 0
  omega

theorem five_generator (g : Generator 5 b c d) :
    Two 5 b c d 1 ∨ (Two 5 b c d 3 ∧ 3*d % 5 = 1) := by
  rcases first_two_or_one g with h | h
  · exact Or.inl h
  obtain ⟨_,hb,hbc,hcd,_,_,_⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ : b = 1 ∧ c = 1 ∧ d = 2 := by omega
  right
  unfold Two
  decide

theorem unit_six {x : ℤ} (lo : 1 ≤ x) (hi : x < 6)
    (h₂ : 0 < 2*x % 6) (h₃ : 0 < 3*x % 6) : x = 1 ∨ x = 5 := by
  interval_cases x <;> omega

theorem six_impossible (g : Generator 6 b c d) (interior : Interior 6 b c d) : False := by
  obtain ⟨s,hs,ht,he⟩ := interior
  obtain ⟨hb,hc,hd⟩ := g.regular s hs ht
  have hi : s ≤ 3 := by omega
  obtain ⟨_,h₁,h₂,h₃,h₄,_,reg⟩ := g
  obtain ⟨b₂,c₂,d₂⟩ := reg 2 (by decide) (by decide)
  obtain ⟨b₃,c₃,d₃⟩ := reg 3 (by decide) (by decide)
  have ub := unit_six h₁ (by omega) b₂ b₃
  have uc := unit_six (x := c) (by omega) (by omega) c₂ c₃
  have ud := unit_six (by omega) h₄ d₂ d₃
  clear hb hc hd b₂ c₂ d₂ b₃ c₃ d₃ reg
  rcases ub with rfl | rfl <;> rcases uc with rfl | rfl <;>
    rcases ud with rfl | rfl <;> interval_cases s <;> omega

/-- Once the uniform height is at most two, all remaining volumes are impossible.
    Rows are ordered by numerators 1,b,c,d as X,Y,W,Z. -/
theorem small_volumes (g : Generator n b c d) (interior : Interior n b c d)
    (hx : ∀ j, |X j| ≤ 2) (hy : ∀ j, |Y j| ≤ 2)
    (hw : ∀ j, |W j| ≤ 2) (hz : ∀ j, |Z j| ≤ 2)
    (cong : ∀ j, n ∣ Y j - b*X j)
    (conz : ∀ j, n ∣ Z j - d*X j)
    (zero : ∀ j, X j + Y j + W j + Z j = 0)
    (bound : ∀ s, Two n b c d s → ∀ j, |Z j| ≤ s*d % n)
    (first : Two n b c d 1 → ∀ j, |Z j| ≤ 1)
    (volume : |det X Y Z| = n*n) : False := by
  have hn := g.volume
  have hmax := det_bound hx hy hz
  have hi : n ≤ 6 := by
    by_contra! bad
    nlinarith [show 7 ≤ n by omega]
  interval_cases n
  · obtain ⟨rfl,rfl,rfl⟩ := four_generator g interior
    simp only [one_mul] at cong conz
    have even : ∀ j, 2 ∣ X j := fun j =>
      four_column (hx j) (hy j) (hw j) (hz j) (cong j) (conz j) (zero j)
    have hdiv := four_det even cong conz
    have hrange := abs_le.mp volume.le
    have he : det X Y Z = 0 := by omega
    rw [he,abs_zero] at volume
    omega
  · have h₁ : ∀ j, |Z j| ≤ 1 := by
      rcases five_generator g with h | ⟨h,he⟩
      · exact first h
      · intro j
        rw [← he]
        exact bound 3 h j
    have := det_bound hx hy h₁
    omega
  · exact six_impossible g interior

/-- Arithmetic endpoint of the tetrahedron argument. H can be the maximum
    of the four least age-two numerators, attained in the first coordinate. -/
theorem impossible (g : Generator n b c d) (interior : Interior n b c d)
    (hx : ∀ j, |X j| ≤ H) (hy : ∀ j, |Y j| ≤ H)
    (hw : ∀ j, |W j| ≤ H) (hz : ∀ j, |Z j| ≤ H)
    (cong : ∀ j, n ∣ Y j - b*X j)
    (conz : ∀ j, n ∣ Z j - d*X j)
    (zero : ∀ j, X j + Y j + W j + Z j = 0)
    (least : ∀ s, Two n b c d s → H ≤ s)
    (bound : ∀ s, Two n b c d s → ∀ j, |Z j| ≤ s*d % n)
    (volume : |det X Y Z| = n*n) : False := by
  have nonzero : det X Y Z ≠ 0 := by
    intro he
    rw [he, abs_zero] at volume
    have hn := g.volume
    nlinarith
  have cap := height_le_two g least hx hy cong nonzero
  exact small_volumes g interior (fun j => (hx j).trans cap) (fun j => (hy j).trans cap)
    (fun j => (hw j).trans cap) (fun j => (hz j).trans cap) cong conz zero
    bound (fun h j => (hz j).trans (least 1 h)) volume

end TradeHeight
