import TVOrder

/-!
# Excluding a reversed outcome in a three-dimensional box

Coordinates X,Y,Z are signed and permuted physical counts. The lattice
coordinates x,y,z give the scaled score x+y+z. A loser with x positive
would force another point into the box, with score exactly d-1.
-/

namespace ThreeVote.Farey

/-- The signed transformation and the physical bounds. -/
structure Panel where
  L : ℤ
  R : ℤ
  S : ℤ
  H : ℤ
  E : ℤ
  F : ℤ
  J : ℤ
  G : ℤ
  I : ℤ
  lx : ℤ
  ux : ℤ
  ly : ℤ
  uy : ℤ
  lz : ℤ
  uz : ℤ

def inside (w : Panel) (x y z : ℤ) : Prop :=
  (w.lx ≤ w.L*x - (w.R*y + w.S*z) ∧ w.L*x - (w.R*y + w.S*z) ≤ w.ux) ∧
  (w.ly ≤ w.H*y - w.E*x - w.F*z ∧ w.H*y - w.E*x - w.F*z ≤ w.uy) ∧
  (w.lz ≤ w.J*z - w.G*x - w.I*y ∧ w.J*z - w.G*x - w.I*y ≤ w.uz)

private def exchange (w : Panel) : Panel :=
  ⟨w.L,w.S,w.R,w.J,w.G,w.I,w.H,w.E,w.F,w.lx,w.ux,w.lz,w.uz,w.ly,w.uy⟩

private theorem swapped {w : Panel} {x y z : ℤ} :
    inside (exchange w) x z y ↔ inside w x y z := by
  simp only [inside,exchange,add_comm (w.S*z) (w.R*y)]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

private theorem ceiling {T r : ℤ} (hr : 0 < r) :
    ∃ k, T ≤ r*k ∧ r*k < T+r := by
  let k := -T / r
  have lo := (Int.le_ediv_iff_mul_le hr).mp (le_refl k : k ≤ -T / r)
  have hi := (Int.ediv_lt_iff_lt_mul hr).mp (show -T / r < k+1 by unfold k; omega)
  exact ⟨-k,by linarith,by linarith⟩

private theorem choose_step {L R S u a b x y z : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hR : 0 < R) (hS : 0 < S)
    (hu : 0 ≤ u) (strict : u < L - (a-1)*R - (b-1)*S)
    (hx : 0 < x) (hy : a ≤ y) (hz : x+y+z ≤ 0)
    (board : L*x - (R*y + S*z) ≤ u) :
    ∃ t, a ≤ t ∧ t ≤ y ∧ t*x < y+x ∧
      u-(R-S) < L-(R*t+S*(a+b-2-t)) ∧ L-(R*t+S*(a+b-2-t)) ≤ u := by
  have room : u < L := by
    linarith only [strict, mul_nonneg (show 0 ≤ a-1 by omega) hR.le,
      mul_nonneg (show 0 ≤ b-1 by omega) hS.le]
  have low : (L+S)*x-u ≤ (R-S)*y := by
    linarith only [board,mul_nonpos_of_nonneg_of_nonpos hS.le hz]
  have rp : 0 < R-S := by
    by_contra! bad
    have neg := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ y by omega)
    have pos := mul_nonneg (show 0 ≤ L+S by omega) (show 0 ≤ x-1 by omega)
    linarith only [neg,pos,low,room,hS]
  let T := L-u-S*(a+b-2)
  obtain ⟨t,lo,hi⟩ := ceiling (T := T) rp
  have at₀ : a ≤ t := by
    by_contra! lt
    have le := mul_le_mul_of_nonneg_left (show t ≤ a-1 by omega) rp.le
    unfold T at lo
    linarith only [le,lo,strict]
  have tx : t*x < y+x := by
    have a₀ := mul_nonneg hu (show 0 ≤ x-1 by omega)
    have b₀ := mul_nonneg (mul_nonneg hS.le (show 0 ≤ a+b-1 by omega)) hx.le
    have h := mul_lt_mul_of_pos_right hi hx
    unfold T at h
    apply lt_of_mul_lt_mul_left _ rp.le
    linarith only [a₀,b₀,low,h]
  have ty : t ≤ y := by
    by_contra! gt
    have h := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ x-1 by omega)
    linarith
  unfold T at lo hi
  exact ⟨t,at₀,ty,tx,by linarith only [hi],by linarith only [lo]⟩

private theorem forbidden {w : Panel} {a b x y z : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hR : 0 < w.R) (hS : 0 < w.S)
    (hH : 0 < w.H) (hF : 0 < w.F) (hJ : 0 < w.J) (hI : 0 < w.I) (hG : 0 < w.G)
    (hRatio : w.H ≤ w.F*(a+b-2))
    (h₀ : inside w 0 0 0) (h₁ : inside w 0 a b) (h₂ : inside w 1 (a-1) b)
    (h₃ : inside w 1 a (b-1)) (strict : w.ux < w.L-(a-1)*w.R-(b-1)*w.S)
    (hx : 0 < x) (hy : a ≤ y) (hz : x+y+z ≤ 0) (point : inside w x y z) :
    ∃ t, inside w 1 t (a+b-2-t) := by
  have ux := h₀.1.2
  have uy := h₀.2.1.2
  simp only [mul_zero,add_zero,sub_zero] at ux uy
  obtain ⟨t,ht,ty,tx,wl,wu⟩ := choose_step ha hb hR hS ux strict hx hy hz point.1.2
  have lpos : 0 < w.L := by
    linarith only [ux,strict,mul_nonneg (show 0 ≤ a-1 by omega) hR.le,
      mul_nonneg (show 0 ≤ b-1 by omega) hS.le]
  have hx₁ : 1 ≤ x := by omega
  have tw : a+b-2-t ≤ b-1 := by omega
  have zw : z ≤ a+b-2-t := by omega
  refine ⟨t,⟨?_,by simpa only [mul_one] using wu⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁.1.1,h₂.1.2,wl,lpos,hS]
  · linarith only [h₃.2.1.1,mul_le_mul_of_nonneg_left ht hH.le,
      mul_le_mul_of_nonneg_left tw hF.le]
  · have low := mul_nonpos_of_nonneg_of_nonpos hF.le hz
    have top := mul_le_mul_of_nonneg_right hRatio hx.le
    have step := mul_lt_mul_of_pos_left tx (add_pos hH hF)
    have inc := mul_le_mul_of_nonneg_left hx₁ uy
    apply le_of_mul_le_mul_right _ hx
    linarith only [point.2.1.2,low,top,step,inc]
  · linarith only [point.2.2.1,mul_le_mul_of_nonneg_left zw hJ.le,
      mul_le_mul_of_nonneg_left hx₁ hG.le,mul_le_mul_of_nonneg_left ty hI.le]
  · linarith only [h₃.2.2.2,mul_le_mul_of_nonneg_left tw hJ.le,
      mul_le_mul_of_nonneg_left ht hI.le]

theorem positive_wins {w : Panel} {a b : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hR : 0 < w.R) (hS : 0 < w.S)
    (hH : 0 < w.H) (hE : 0 < w.E) (hF : 0 < w.F)
    (hJ : 0 < w.J) (hG : 0 < w.G) (hI : 0 < w.I)
    (ratioY : w.H ≤ w.F*(a+b-2)) (ratioZ : w.J ≤ w.I*(a+b-2))
    (h₀ : inside w 0 0 0) (h₁ : inside w 0 a b) (h₂ : inside w 1 (a-1) b)
    (h₃ : inside w 1 a (b-1)) (strict : w.ux < w.L-(a-1)*w.R-(b-1)*w.S)
    (gap : ∀ i j k, inside w i j k → i+j+k ≤ 0 ∨ a+b ≤ i+j+k)
    {x y z : ℤ} (hx : 0 < x) (point : inside w x y z) : a+b ≤ x+y+z := by
  by_contra! bad
  have hz := (gap x y z point).resolve_right (not_le.mpr bad)
  by_cases ya : a ≤ y
  · obtain ⟨t,ht⟩ := forbidden ha hb hR hS hH hF hJ hI hG ratioY
      h₀ h₁ h₂ h₃ strict hx ya hz point
    have := gap _ _ _ ht
    omega
  have zb : b ≤ z := by
    by_contra! bz
    have ux := h₀.1.2
    simp only [mul_zero,add_zero,sub_zero] at ux
    have lpos : 0 < w.L := by
      linarith only [ux,strict,mul_nonneg (show 0 ≤ a-1 by omega) hR.le,
        mul_nonneg (show 0 ≤ b-1 by omega) hS.le]
    linarith only [point.1.2,strict,mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) lpos.le,
      mul_le_mul_of_nonneg_left (show y ≤ a-1 by omega) hR.le,
      mul_le_mul_of_nonneg_left (show z ≤ b-1 by omega) hS.le]
  have strict' : w.ux < w.L-(b-1)*w.S-(a-1)*w.R := by linarith
  rw [add_comm a b] at ratioZ
  obtain ⟨t,ht⟩ := forbidden (w := exchange w) hb ha hS hR hJ hI hH hF hE ratioZ
    (swapped.mpr h₀) (swapped.mpr h₁) (swapped.mpr h₃) (swapped.mpr h₂)
    strict' hx zb (by omega : x+z+y ≤ 0) (swapped.mpr point)
  have := gap _ _ _ (swapped.mp ht)
  omega

end ThreeVote.Farey

#print axioms ThreeVote.Farey.positive_wins
