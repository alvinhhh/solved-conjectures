import ApprovalClip

namespace ApprovalBound.Clipped

open Lean.Grind Std

variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

/-- The scaled quantities are l = max (7*z - 4) 0 and p = 1260 P.
The difference p-p' pays for a batch at the left endpoint of the step. -/
structure Charge (a r h m p p' z : K) where
  M : K
  l : K
  unit : 0 ≤ a
  seen : 0 ≤ r
  fresh : 0 ≤ h
  cap : r+h ≤ 1
  average : a*M ≤ h
  missed : 1-r ≤ M
  reciprocal : (z=1 ∧ M ≤ 1) ∨ (1 ≤ M ∧ z*M=1 ∧ 0 ≤ z ∧ z ≤ 1)
  low : 0 ≤ l
  high : l ≤ 3
  price : 7*z-4 ≤ l
  drop : 87*l*m ≤ p-p'

variable {a j e r x d h c b m p p' q q' z : K}

theorem cover_clock (s : Charge a r h m p p' z)
    (he : 0 ≤ e) (hj : 0 ≤ j) (prior : j*a ≤ (1+e)*r) (chosen : r < j*h) :
    (j+1)*a ≤ (1+e)*(r+h) ∧ a ≤ (z+e)*h := by
  have hjp : 0 < j := by
    by_cases hj0 : j = 0
    · subst j
      have := s.seen
      grind
    · grind
  have hb : a ≤ (1+e)*h := by
    have ha := OrderedRing.mul_lt_mul_of_pos_left chosen (show 0 < 1+e by grind)
    apply Classical.byContradiction
    intro hn
    have hx := OrderedRing.mul_lt_mul_of_pos_left (show (1+e)*h < a by grind) hjp
    grind
  constructor
  · grind
  · rcases s.reciprocal with ⟨hz,_⟩ | ⟨_,hz,hz0,_⟩
    · grind
    · have hx := OrderedRing.mul_le_mul_of_nonneg_left s.average hz0
      have hy := congrArg (fun t : K => a*t) hz
      have := OrderedRing.mul_nonneg he s.fresh
      grind

theorem score_clock (s : Charge a r h m p p' z) :
    a*(1-r) ≤ z*h ∧ z*h ≤ h := by
  rcases s.reciprocal with ⟨hz,_⟩ | ⟨_,hz,hz0,hz1⟩
  · have := s.average
    have := OrderedRing.mul_le_mul_of_nonneg_left s.missed s.unit
    rw [hz]
    grind
  · have hx := OrderedRing.mul_le_mul_of_nonneg_left s.average hz0
    have hy := congrArg (fun t : K => a*t) hz
    have hw := OrderedRing.mul_nonneg s.unit s.seen
    have hu := OrderedRing.mul_le_mul_of_nonneg_right hz1 s.fresh
    grind

/-- q = 1260 Q(e). The positive part is recorded on scale nine. -/
def Credit (e q : K) : Prop :=
  (2 ≤ 9*e ∧ q=0) ∨ (9*e ≤ 2 ∧ 9*q=70*(2-9*e)*(2-9*e))

theorem credit_nonneg (h : Credit e q) : 0 ≤ q := by
  have := OrderedRing.sq_nonneg (a := 2-9*e)
  unfold Credit at h
  grind

theorem credit_step (ha : 0 ≤ a) (hq : Credit e q) (hq' : Credit (e+a) q') :
    q' ≤ q ∧ 140*a*(2-9*(e+a)) ≤ q-q' := by
  have hn := credit_nonneg hq
  rcases hq' with ⟨ht,h0⟩ | ⟨ht,hs⟩
  · have := OrderedRing.mul_nonneg ha (show 0 ≤ 9*(e+a)-2 by grind)
    grind
  · have hpre : 9*q=70*(2-9*e)*(2-9*e) := by
      rcases hq with ⟨ht',he'⟩ | ⟨_,he'⟩
      · have he : 9*e=2 := by grind
        rw [he]
        grind
      · exact he'
    have hpos := OrderedRing.mul_nonneg ha (show 0 ≤ 2-9*(e+a) by grind)
    have hsquare := OrderedRing.sq_nonneg (a := a)
    grind

theorem score_cost (s : Charge a r h m p p' z) (he : 0 ≤ e)
    (hq : Credit e q) (hq' : Credit (e+a) q') :
    1260*a*(1-r) ≤ (980*z+1260*(e+a))*h + q-q' := by
  obtain ⟨h1,h2⟩ := score_clock s
  obtain ⟨h3,h4⟩ := credit_step s.unit hq hq'
  have h5 : a*(1-r) ≤ h := by grind
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left h5 (show 0 ≤ e+a by
    have := s.unit
    grind)
  by_cases ht : 2 ≤ 9*(e+a)
  · have h7 : 0 ≤ a*(1-r) := OrderedRing.mul_nonneg s.unit (by
      have := s.cap
      have := s.fresh
      grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ 9*(e+a)-2 by grind) h7
    grind
  · have h7 := OrderedRing.mul_nonneg s.unit s.seen
    have := OrderedRing.mul_nonneg (show 0 ≤ 2-9*(e+a) by grind) h7
    grind

end ApprovalBound.Clipped
