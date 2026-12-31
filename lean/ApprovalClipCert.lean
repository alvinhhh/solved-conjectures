import ApprovalClipFlow

namespace ApprovalBound.Clipped

open Lean.Grind Std

variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

/-- A finite sequence of coverage and score steps. The indices record
time, represented mass, scaled score time, score loss, discount, and the
two remaining reserves. No prefix conclusion is assumed. -/
inductive Trace (a : K) : K → K → K → K → K → K → K → Prop
  | start {p q : K} (hq : Credit 0 q) (hp : 0 ≤ p) (ht : p+q ≤ 372) :
      Trace a 0 0 0 0 0 p q
  | cover {j r e x d h c b m p p' q z : K}
      (prior : Trace a j r e x d p q)
      (s : Charge a r h m p p' z) (batch : Batch h c b m) (hp : 0 ≤ p')
      (chosen : r < j*h) :
      Trace a (j+1) (r+h) e (x+a-c) (d+b) p' q
  | score {j r e x d h c b m p p' q q' z : K}
      (prior : Trace a j r e x d p q)
      (s : Charge a r h m p p' z) (batch : Batch h c b m) (hp : 0 ≤ p')
      (credit : Credit (e+a) q') :
      Trace a (j+1) (r+h) (e+a) x (d+b) p' q'

/-- 1260 times the potential in the clipping proof. -/
def value (r e x d p q : K) : K :=
  1260*x + 1092*d + p + q + 1260*e*(1-r) - 720*r

variable {a j r e x d p q : K}

theorem ledger (ht : Trace a j r e x d p q) :
    0 ≤ j ∧ 0 ≤ e ∧ r ≤ 1 ∧ j*a ≤ (1+e)*r ∧ Credit e q ∧
    0 ≤ p ∧ value r e x d p q ≤ 372 := by
  induction ht with
  | start hq hp ht =>
    unfold value
    grind
  | cover prior s hs hp chosen ih =>
    obtain ⟨hj, he, _, hjr, hq, _, hb⟩ := ih
    obtain ⟨hclock, htime⟩ := cover_clock s he hj hjr chosen
    have hx := (batch_cost hs s.low s.price s.high).1
    have hp' := s.drop
    have hcap := s.cap
    unfold value at hb ⊢
    grind
  | score prior s hs hp hq ih =>
    obtain ⟨hj, he, _, hjr, hold, _, hb⟩ := ih
    have ht := score_cost s he hold hq
    have hc := score_clock s
    have hx := (batch_cost hs s.low s.price s.high).2
    have hp' := s.drop
    have hcap := s.cap
    have ha := s.unit
    have hy := OrderedRing.mul_nonneg he s.fresh
    have hz := OrderedRing.mul_nonneg ha s.fresh
    unfold value at hb ⊢
    grind

/-- Complete the bound with the voters who are unrepresented at this prefix. -/
theorem prefix_loss {c b m : K} (ht : Trace a j r e x d p q)
    (unseen : Batch (1-r) c b m) : 15*x ≤ 13*(1-(d+b)) := by
  obtain ⟨_, he, hr, _, hq, hp, hb⟩ := ledger ht
  have hv := credit_nonneg hq
  have hm := OrderedRing.mul_nonneg he (show 0 ≤ 1-r by grind)
  have hs := batch_limit unseen
  unfold value at hb
  grind

/-- Given positive total score H and scale a, a challenger satisfying
the weighted score comparison cannot give a common gain above 13/15. -/
theorem common_gain {c b m H gain : K} (ht : Trace a j r e x d p q)
    (unseen : Batch (1-r) c b m) (positive : 0 < a*H)
    (total : a*H = 1-(d+b)) (compare : a*H*gain ≤ x) :
    15*gain ≤ 13 := by
  have hx := prefix_loss ht unseen
  apply Classical.byContradiction
  intro hn
  have h := OrderedRing.mul_lt_mul_of_pos_left (show 13 < 15*gain by grind) positive
  grind

end ApprovalBound.Clipped
