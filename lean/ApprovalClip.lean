import Init

namespace ApprovalBound.Clipped

open Lean.Grind Std

variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

/-- t is the excess over one in scaled coverage. The clipped marginal w is
specified by a relation so that the calculation needs no division. -/
def Marginal (t w : K) : Prop :=
  0 ≤ t ∧ ((29*t ≤ 31 ∧ 28*(15-13*t)*w = 3*(31-29*t)) ∨ (31 ≤ 29*t ∧ w = 0))

variable {t w z l : K}

theorem polynomial (t : K) : 0 < 3393*t*t - 5707*t + 2400 := by
  have h := OrderedRing.sq_nonneg (a := 6786*t - 5707)
  grind

private theorem cancel_left {a b c : K} (hp : 0 < c) (hle : c*a ≤ c*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hlt := OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) hp
  grind

theorem marginal_caps (h : Marginal t w) :
    0 ≤ w ∧ 9*w ≤ 2 ∧ (1+t)*w < 1 ∧ 273*t*w ≤ 40 ∧ 364*t*w ≤ 420*w := by
  obtain ⟨ht, (⟨hs, he⟩ | ⟨_, he⟩)⟩ := h
  · have hd : 0 < 28*(15-13*t) := by grind
    have hw : 0 ≤ w := cancel_left hd (by grind)
    have hu : 9*w ≤ 2 := cancel_left hd (by grind)
    have hb : 273*t*w ≤ 40 := by
      apply cancel_left hd
      have he' := congrArg (fun x : K => t*x) he
      have hp := polynomial t
      grind
    grind
  · subst w
    grind

/-- Both charges follow from the same cut at l = max (7*z - 4) 0.
Any l between that cut and three also works. -/
theorem marginal_cost (h : Marginal t w) (hl : 0 ≤ l)
    (hlz : 7*z - 4 ≤ l) (hl3 : l ≤ 3) :
    1260*z - 720 - 1260*w + 1092*t*w ≤ 87*l*(1+t) ∧
    980*z - 720 + 1092*t*w ≤ 87*l*(1+t) := by
  obtain ⟨hw, hu, _, hb, hd⟩ := marginal_caps h
  have hp : 1092*t*w ≤ 1 + 261*t := by
    unfold Marginal at h
    grind
  constructor
  · rcases h.2 with ⟨hs,he⟩ | ⟨hs,he⟩
    · have hx := OrderedRing.mul_le_mul_of_nonneg_right hl3
        (show 0 ≤ 31 - 29*t by grind)
      grind
    · have hx := OrderedRing.mul_nonneg hl (show 0 ≤ 29*t - 31 by grind)
      grind
  · by_cases hs : 87*t ≤ 53
    · have hx := OrderedRing.mul_le_mul_of_nonneg_right hl3
        (show 0 ≤ 53-87*t by grind)
      grind
    · have hx := OrderedRing.mul_nonneg hl (show 0 ≤ 87*t-53 by grind)
      grind

/-- A finite batch. Coordinates are mass, marginal mass, excess times
marginal mass, and the decrease of total scaled coverage. -/
inductive Batch : K → K → K → K → Prop
  | empty : Batch 0 0 0 0
  | add {h c d m p t w : K} (hs : Batch h c d m) (hp : 0 ≤ p) (hw : Marginal t w) :
      Batch (h+p) (c+p*w) (d+p*t*w) (m+p*(1+t))

variable {h c d m : K}

theorem batch_limit (hs : Batch h c d m) : 1092*d ≤ 160*h := by
  induction hs with
  | empty => grind
  | add hs hp hw ih =>
    have ha := OrderedRing.mul_le_mul_of_nonneg_left (marginal_caps hw).2.2.2.1 hp
    grind

theorem batch_cost (hs : Batch h c d m) (hl : 0 ≤ l) (hlz : 7*z - 4 ≤ l) (hl3 : l ≤ 3) :
    (1260*z-720)*h - 1260*c + 1092*d ≤ 87*l*m ∧
    (980*z-720)*h + 1092*d ≤ 87*l*m := by
  induction hs with
  | empty => grind
  | add hs hp hw ih =>
    obtain ⟨hcov,hscore⟩ := marginal_cost hw hl hlz hl3
    have ha := OrderedRing.mul_le_mul_of_nonneg_left hcov hp
    have hb := OrderedRing.mul_le_mul_of_nonneg_left hscore hp
    grind

end ApprovalBound.Clipped
