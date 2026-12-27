import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A box cannot exclude the eight tetrahedron points

Normalize vertex coordinates in each direction to lie in the unit
interval. Sort the four coefficients once, independently of direction.
One of the two complementary coefficient lists then has a triple
whose pairwise sums are at least one.
-/

namespace TradeSpectrum

def unit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
def cube (x : Fin 3 → ℝ) : Prop := ∀ i, unit (x i)

private theorem side {a b c d x y z t s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (hc : 1 ≤ b+c) (hd : 1 ≤ b+d)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hs : s = a*x+b*y+c*z+d*t) (hy' : s < y) :
    unit (s-z) ∧ unit (s-t) ∧ unit (x+y+z+t-s-x) := by
  have h : z+t < s := by
    by_contra! hneg
    linarith [mul_nonneg ha.le hx, mul_pos hb (sub_pos.mpr hy'),
      mul_nonneg (show 0 ≤ c+b-1 by linarith) hz,
      mul_nonneg (show 0 ≤ d+b-1 by linarith) ht,
      mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr hneg)]
  unfold unit
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem collision {a b c d x y z t s v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (hc : 1 ≤ b+c) (hd : 1 ≤ b+d) (sum : a+b+c+d = 2)
    (hx : unit x) (hy : unit y) (hz : unit z) (ht : unit t)
    (hs : s = a*x+b*y+c*z+d*t) (hv : v = x+y+z+t-s) (fail : ¬unit (s-y)) :
    unit (s-z) ∧ unit (s-t) ∧ unit (v-x) := by
  rw [hv]
  by_cases h : s < y
  · exact side ha hb hb' hc hd hx.1 hy.2 hz.1 ht.1 hs h
  have neg : 1 < s-y := lt_of_not_ge (fun e => fail ⟨sub_nonneg.mpr (le_of_not_gt h),e⟩)
  have eq : 2-s = a*(1-x)+b*(1-y)+c*(1-z)+d*(1-t) := by linarith
  obtain ⟨p,q,r⟩ := side ha hb hb' hc hd (sub_nonneg.mpr hx.2)
    (show 1-y ≤ 1 by linarith [hy.1]) (sub_nonneg.mpr hz.2) (sub_nonneg.mpr ht.2)
    eq (by linarith)
  unfold unit at p q r ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem triple {a b c d : ℝ} {x y z t s v : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hb' : b < 1) (hc' : c < 1) (hd' : d < 1)
    (bc : 1 ≤ b+c) (bd : 1 ≤ b+d) (cd : 1 ≤ c+d) (sum : a+b+c+d = 2)
    (hx : cube x) (hy : cube y) (hz : cube z) (ht : cube t)
    (hs : ∀ i, s i = a*x i+b*y i+c*z i+d*t i)
    (hv : ∀ i, v i = x i+y i+z i+t i-s i) :
    cube (s-y) ∨ cube (s-z) ∨ cube (s-t) ∨ cube (v-x) := by
  by_contra! bad
  obtain ⟨i,fi⟩ := not_forall.mp bad.1
  obtain ⟨j,fj⟩ := not_forall.mp bad.2.1
  obtain ⟨k,fk⟩ := not_forall.mp bad.2.2.1
  obtain ⟨l,fl⟩ := not_forall.mp bad.2.2.2
  have hi := collision ha hb hb' bc bd sum (hx i) (hy i) (hz i) (ht i) (hs i) (hv i) fi
  have hj := collision ha hc hc' (by linarith : 1 ≤ c+b) cd
    (by linarith : a+c+b+d = 2) (hx j) (hz j) (hy j) (ht j)
    (show s j = _ by linarith [hs j]) (show v j = _ by linarith [hv j]) fj
  have hk := collision ha hd hd' (by linarith : 1 ≤ d+b) (by linarith : 1 ≤ d+c)
    (by linarith : a+d+b+c = 2) (hx k) (ht k) (hy k) (hz k)
    (show s k = _ by linarith [hs k]) (show v k = _ by linarith [hv k]) fk
  have hij : i ≠ j := by rintro rfl; exact fj hi.1
  have hik : i ≠ k := by rintro rfl; exact fk hi.2.1
  have hil : i ≠ l := by rintro rfl; exact fl hi.2.2
  have hjk : j ≠ k := by rintro rfl; exact fk hj.2.1
  have hjl : j ≠ l := by rintro rfl; exact fl hj.2.2
  have hkl : k ≠ l := by rintro rfl; exact fl hk.2.2
  omega

theorem eight_points {a b c d : ℝ} {x y z t s v : Fin 3 → ℝ}
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (hd : d < 1)
    (sum : a+b+c+d = 2)
    (hx : cube x) (hy : cube y) (hz : cube z) (ht : cube t)
    (hs : ∀ i, s i = a*x i+b*y i+c*z i+d*t i)
    (hv : ∀ i, v i = x i+y i+z i+t i-s i) :
    (cube (s-y) ∨ cube (s-z) ∨ cube (s-t) ∨ cube (v-x)) ∨
    (cube (v-z) ∨ cube (v-y) ∨ cube (v-x) ∨ cube (s-t)) := by
  rcases le_total 1 (b+c) with high|low
  · left
    exact triple ha (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hd high (by linarith) (by linarith) sum hx hy hz ht hs hv
  · right
    exact triple (a := 1-d) (b := 1-c) (c := 1-b) (d := 1-a)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) ht hz hy hx (fun i => by linarith [hv i, hs i]) (fun i => by linarith [hv i])

end TradeSpectrum

#print axioms TradeSpectrum.eight_points
