import TrPlane

/-!
# Four classes and five ties

The four entries are ordinary nonnegative class counts in price order.
Only the first two specified quota ties win.
-/

namespace TradeSpectrum

structure Row where
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ

def box (h : ℤ) (p : Row) : Prop :=
  0 ≤ p.i ∧ p.i ≤ h ∧ 0 ≤ p.j ∧ p.j ≤ h+1 ∧
  0 ≤ p.k ∧ p.k ≤ 2*h+1 ∧ 0 ≤ p.l ∧ p.l ≤ h+3

def last (h s : ℤ) : ℤ := if h = 1 then h+2+s else 1-s

def fromPlane (h u v s z : ℤ) : Row :=
  ⟨h-z, h+u, h+v, last h s⟩

def image (h x y z : ℤ) : Row :=
  fromPlane h (z+x-h*y) (z-h*x+(h+1)*y) (z-(h+1)*(x+y)) z

def rowA (h : ℤ) := image h 0 0 0
def rowE (h : ℤ) := image h 1 1 h
def rowB (h : ℤ) := image h 1 0 0
def rowC (h : ℤ) := image h 0 1 0
def rowD (h : ℤ) := image h 0 0 1

def score (h : ℤ) (p : Row) : ℤ := d h*p.i + a h*p.j + b h*p.k + |c h| * p.l
def quota (h : ℤ) : ℤ := score h (rowA h)
def wins (h : ℤ) (p : Row) : Prop :=
  quota h < score h p ∨ p = rowA h ∨ p = rowE h

private theorem c_neg {h : ℤ} (h2 : 2 ≤ h) : c h < 0 := by
  unfold c
  nlinarith

theorem order {h : ℤ} (hh : 1 ≤ h) :
    0 < |c h| ∧ |c h| < b h ∧ b h < a h ∧ a h < d h := by
  rcases hh.eq_or_lt with hh|hh
  · subst h
    norm_num [a,b,c,d]
  · rw [abs_of_neg (c_neg (by omega : 2 ≤ h))]
    unfold a b c d
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem score_change {h : ℤ} (hh : 1 ≤ h) (u v s z : ℤ) :
    score h (fromPlane h u v s z) - quota h = plane h u v s z := by
  by_cases h1 : h = 1
  · subst h
    norm_num [quota, rowA, image, fromPlane, last, score, plane, a,b,c,d]
    ring
  · simp [quota, rowA, image, fromPlane, last, h1, score, plane,
      abs_of_neg (c_neg (show 2 ≤ h by omega))]
    ring

theorem box_iff (h u v s z : ℤ) :
    box h (fromPlane h u v s z) ↔ limit h u v s z := by
  unfold box fromPlane limit last
  split <;> simp only <;> omega

private theorem map_surjective (h : ℤ) (p : Row) :
    ∃ u v s z, p = fromPlane h u v s z := by
  cases p with
  | mk i j k l =>
    refine ⟨j-h,k-h,(if h = 1 then l-h-2 else 1-l),h-i,?_⟩
    by_cases h1 : h = 1 <;> simp [fromPlane, last, h1]
    all_goals omega

theorem image_iff {h : ℤ} (hh : 1 ≤ h) (p : Row) :
    (box h p ∧ score h p = quota h) ↔ ∃ x y z : ℤ, allowed h x y z ∧ p = image h x y z := by
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨u,v,s,z,rfl⟩ := map_surjective h p
    have ht : plane h u v s z = 0 := by rw [← score_change hh, he, sub_self]
    obtain ⟨x,y,rfl,rfl,rfl⟩ := plane_inverse ht
    exact ⟨x,y,z,(limit_iff hh x y z).mp ((box_iff ..).mp hb),rfl⟩
  · rintro ⟨x,y,z,ht,rfl⟩
    refine ⟨(box_iff ..).mpr ((limit_iff hh x y z).mpr ht), sub_eq_zero.mp ?_⟩
    unfold image
    rw [score_change hh, plane_eq]

theorem ties {h : ℤ} (hh : 1 ≤ h) (p : Row) :
    (box h p ∧ score h p = quota h) ↔
      p = rowA h ∨ p = rowE h ∨ p = rowB h ∨ p = rowC h ∨ p = rowD h := by
  rw [image_iff hh]
  constructor
  · rintro ⟨x,y,z,ha,rfl⟩
    rcases ha with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      simp [rowA, rowE, rowB, rowC, rowD]
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,0,0,by simp [allowed],rfl⟩
    · exact ⟨1,1,h,by simp [allowed],rfl⟩
    · exact ⟨1,0,0,by simp [allowed],rfl⟩
    · exact ⟨0,1,0,by simp [allowed],rfl⟩
    · exact ⟨0,0,1,by simp [allowed],rfl⟩

theorem decisions {h : ℤ} (hh : 1 ≤ h) :
    wins h (rowA h) ∧ wins h (rowE h) ∧ ¬wins h (rowB h) ∧
      ¬wins h (rowC h) ∧ ¬wins h (rowD h) := by
  have bq := ((ties hh (rowB h)).mpr (by simp)).2
  have cq := ((ties hh (rowC h)).mpr (by simp)).2
  have dq := ((ties hh (rowD h)).mpr (by simp)).2
  refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
  · simp only [wins, bq, lt_self_iff_false, false_or, not_or]
    simp [rowA, rowE, rowB, image, fromPlane]
    all_goals omega
  · simp only [wins, cq, lt_self_iff_false, false_or, not_or]
    simp [rowA, rowE, rowC, image, fromPlane]
    all_goals omega
  · simp only [wins, dq, lt_self_iff_false, false_or, not_or]
    simp [rowA, rowE, rowD, image, fromPlane]
    all_goals omega

end TradeSpectrum

#print axioms TradeSpectrum.order
#print axioms TradeSpectrum.score_change
#print axioms TradeSpectrum.box_iff
#print axioms TradeSpectrum.image_iff
#print axioms TradeSpectrum.ties
#print axioms TradeSpectrum.decisions
