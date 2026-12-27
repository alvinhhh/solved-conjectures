import TVComparison
import Mathlib.Data.Finset.Max

/-!
# Farey corrections from the boundary inequalities

The correction in each direction is a finite maximum, computed over the
whole profile box. The extremum can be chosen to have the full parent
difference even when the first uncorrected vector already works.
-/

namespace ThreeVote.Farey

variable {ι : Type*}

def correction (s : Finset ι) (x p : ι → ℤ) (m : ℤ) : Prop :=
  (∀ i ∈ s, 0 < x i → 1 ≤ m*x i + p i) ∧
  ∃ i ∈ s, 0 < x i ∧ p i ≤ (1-m)*x i

theorem choose_correction (s : Finset ι) (x p : ι → ℤ) {j : ι} (hj : j ∈ s)
    (hx : 0 < x j) : ∃ m, correction s x p m := by
  classical
  let r := s.filter (fun i => 0 < x i)
  have ne : r.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hx⟩⟩
  obtain ⟨k,hkr,hk⟩ := Finset.exists_max_image r (fun i => -p i / x i) ne
  obtain ⟨hks,hxk⟩ := Finset.mem_filter.mp hkr
  refine ⟨-p k / x k + 1,?_,k,hks,hxk,?_⟩
  · intro i hi hxi
    have bound := hk i (Finset.mem_filter.mpr ⟨hi,hxi⟩)
    have h : -p i / x i < -p k / x k + 1 := by omega
    have := (Int.ediv_lt_iff_lt_mul hxi).mp h
    omega
  · have := (Int.le_ediv_iff_mul_le hxk).mp (le_refl (-p k / x k))
    linarith

/-- The wall on one physical coordinate, in the two orientations. -/
def wall (r s R a₁ a₂ x p q : ℤ) : Prop :=
  (r*(1-a₂) + s*(1+a₁) - R)*x < r*p + s*q

private theorem lower {r s R a₁ a₂ x p q k : ℤ}
    (hr : 0 < r) (hR : R < s) (hs : 0 < s) (hx : 0 < x)
    (hw : wall r s R a₁ a₂ x p q) (hp : p ≤ (1-k)*x) (hk : a₂ ≤ k) :
    a₁*x < q ∧ (s ≤ r → (a₁+k-a₂)*x < q) := by
  have pos := mul_pos (sub_pos.mpr hR) hx
  have inc := mul_nonneg (sub_nonneg.mpr hk) hx.le
  have bound := mul_le_mul_of_nonneg_left hp hr.le
  unfold wall at hw
  constructor
  · apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [hw, bound, pos, mul_nonneg hr.le inc]
  · intro h
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [hw, bound, pos, mul_nonneg (sub_nonneg.mpr h) inc]

theorem corrected_witness {s : Finset ι} {x p q : ι → ℤ}
    {m r r' R a₁ a₂ : ℤ} (hr : 0 < r) (hR : R < r') (hs : 0 < r')
    (hw : ∀ i ∈ s, 0 < x i → wall r r' R a₁ a₂ (x i) (p i) (q i))
    (j : ι) (hj : j ∈ s) (hx : x j = 1) (hp : p j = 1-a₂) (hq : q j = 1+a₁)
    (hm : correction s x p m) :
    a₂ ≤ m ∧ ∃ i ∈ s, extreme m (a₁+a₂) (x i) (p i) (q i) ∧
      (r' ≤ r → a₂ ≤ a₁ → m*x i < q i) := by
  have bound := hm.1 j hj (by omega)
  rw [hx,hp,mul_one] at bound
  refine ⟨by omega, ?_⟩
  by_cases eq : m = a₂
  · refine ⟨j,hj,?_,?_⟩
    · unfold extreme
      rw [hx,hp,hq,mul_one,mul_one]
      omega
    · intro _ h
      rw [hx,mul_one,hq]
      omega
  obtain ⟨i,hi,hxi,hpi⟩ := hm.2
  have H := lower hr hR hs hxi (hw i hi hxi) hpi (by omega)
  refine ⟨i,hi,⟨hxi,hpi,?_⟩,?_⟩
  · have h := mul_le_mul_of_nonneg_right (show 1-m ≤ -a₂ by omega) hxi.le
    linarith only [hpi,h,H.1]
  · intro h g
    have step := mul_le_mul_of_nonneg_right (show m ≤ a₁+m-a₂ by omega) hxi.le
    exact step.trans_lt (H.2 h)

private theorem axis_pos {A B C D E G X P Q a₁ b₂ : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (det : A*D < B*C) (ha : 1 ≤ a₁) (hb : 1 ≤ b₂)
    (hE : a₁*B < E) (hG : b₂*C < G) (hX : 0 < X)
    (hY : E*X-1 ≤ B*Q-A*P) (hZ : G*X-1 ≤ C*P-D*Q) :
    b₂*X < P ∧ 0 ≤ Q ∧ E*X ≤ B*Q := by
  have h₁ := mul_le_mul_of_nonneg_right (show a₁*B+1 ≤ E by omega) hX.le
  have h₂ := mul_le_mul_of_nonneg_right (show b₂*C+1 ≤ G by omega) hX.le
  have h₃ : 0 < B*Q-A*P := by
    have := mul_pos (mul_pos (show 0 < a₁ by omega) hB) hX
    linarith
  have h₄ : 0 < C*P-D*Q := by
    have := mul_pos (mul_pos (show 0 < b₂ by omega) hC) hX
    linarith
  have qpos : 0 < Q := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr det.le)
    exact show 0 < (B*C-A*D)*Q by
      linarith only [mul_pos hC h₃, mul_pos hA h₄]
  have ppos : b₂*X < P := by
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith only [h₂, hZ, mul_pos hD qpos, show 1 ≤ X by omega]
  have p₀ := lt_trans (mul_pos (show 0 < b₂ by omega) hX) ppos
  have ap : 1 ≤ A*P := by have := mul_pos hA p₀; omega
  exact ⟨ppos,qpos.le,by linarith only [ap,hY]⟩

theorem axis_bounds {A B C D E G X P Q a b a₁ b₂ m x p q : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (det : A*D < B*C) (ha : 1 ≤ a₁) (hb : 1 ≤ b₂)
    (hE : a₁*B < E) (hG : b₂*C < G) (hX : 0 < X)
    (hY : E*X-1 ≤ B*Q-A*P) (hZ : G*X-1 ≤ C*P-D*Q)
    (hl : Q-P ≤ a*X) (hu : P-Q ≤ b*X)
    (hm : 1 ≤ m) (h : extreme m a x p q) (hw : B*q-A*p < E*x+B) :
    axis a b b₂ x q X P Q := by
  obtain ⟨pp,qp,be⟩ := axis_pos hA hB hC hD det ha hb hE hG hX hY hZ
  obtain ⟨hx,hp,_⟩ := h
  have hp₀ := hp.trans (mul_nonpos_of_nonpos_of_nonneg (by omega) hx.le)
  have upper : B*q < E*x+B := by linarith only [hw, mul_nonpos_of_nonneg_of_nonpos hA.le hp₀]
  refine ⟨hX,pp,qp,hl,hu,?_⟩
  apply lt_of_mul_lt_mul_left _ hB.le
  linarith only [mul_lt_mul_of_pos_right upper hX, mul_le_mul_of_nonneg_right be hx.le]

end ThreeVote.Farey

#print axioms ThreeVote.Farey.choose_correction
#print axioms ThreeVote.Farey.corrected_witness
#print axioms ThreeVote.Farey.axis_bounds
