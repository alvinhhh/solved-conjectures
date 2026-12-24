import IrrThreshold

/-! The top three classes can meet their external demands exactly. -/
namespace Irr
open Deficit

/-- Three sizes and the numbers of cross edges in the pairs 12, 13 and 23. -/
structure Plan (l t D : ℕ) where
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  card : u+v+w = (l-1)+l+t
  xy : x ≤ u*v
  xz : y ≤ u*w
  yz : z ≤ v*w
  first : (u : ℤ) * ((u : ℤ)-1) + (x+y : ℤ) = u * ((l : ℤ)-2)
  second : (v : ℤ) * ((v : ℤ)-1) + (x+z : ℤ) = v * ((l : ℤ)-1)
  third : (w : ℤ) * ((w : ℤ)-1) + (y+z : ℤ) = w * (l : ℤ)
  total : u * ((l : ℤ)-2) + v * ((l : ℤ)-1) + w * (l : ℤ) =
    ((l : ℤ)-1) * ((l : ℤ)-2) + (l : ℤ)*((l : ℤ)-1) + (l : ℤ)*t + step l t D

theorem plan {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D) (hl : l+1 = t+D) :
    Nonempty (Plan l t D) := by
  obtain ⟨a,b,hb,ha,hk,hf,hp,hu⟩ := two_class_score ht hd hl
  have hkD := (step_range ht hd hl).2
  let u := (l : ℤ)-1-b
  let v := (l : ℤ)-a
  let w := (t : ℤ)+a+b
  let x := score t D (step l t D) b / 2
  let y := b*u-x
  let z := a*v-x
  have hua : a ≤ u := by unfold u; omega
  have hvb : b ≤ v := by unfold v; omega
  have hw : a ≤ w := by unfold w; omega
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 ≤ v := by omega
  have hw0 : 0 ≤ w := by omega
  have hr : b*u ≤ a*v := by
    have h1 : 0 ≤ (a-b)*((l : ℤ)-a-b) := mul_nonneg (by omega) (by omega)
    unfold u v
    nlinarith
  have hxu : x ≤ b*u := by
    change score t D (step l t D) b ≤ 2*b*u at hu
    rw [mul_assoc] at hu
    unfold x
    omega
  have hx0 : 0 ≤ x := by unfold x; omega
  have hy0 : 0 ≤ y := by unfold y; omega
  have hz0 : 0 ≤ z := by unfold z; omega
  have hxx : x ≤ u*v :=
    hxu.trans (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hvb hu0)
  have hyy : y ≤ u*w := by
    have : b*u ≤ u*w := by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (by omega) hu0
    unfold y
    omega
  have hzz : z ≤ v*w := by
    have : a*v ≤ v*w := by
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left hw hv0
    unfold z
    omega
  refine ⟨⟨u.toNat,v.toNat,w.toNat,x.toNat,y.toNat,z.toNat,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold u v w
    omega
  · rw [← Int.toNat_mul hu0 hv0]
    exact Int.toNat_le_toNat hxx
  · rw [← Int.toNat_mul hu0 hw0]
    exact Int.toNat_le_toNat hyy
  · rw [← Int.toNat_mul hv0 hw0]
    exact Int.toNat_le_toNat hzz
  · rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0]
    unfold y u
    ring
  · rw [Int.toNat_of_nonneg hv0, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hz0]
    unfold z v
    ring
  · rw [Int.toNat_of_nonneg hw0, Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hz0]
    have h2 : 2*x = score t D (step l t D) b := by unfold x; omega
    have e : (D : ℤ) = (l : ℤ) + 1 - t := by omega
    rw [← hk] at h2
    unfold score at h2
    rw [e] at h2
    unfold y z u v w
    linarith
  · rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0, Int.toNat_of_nonneg hw0]
    unfold u v w
    linarith

end Irr

#print axioms Irr.Plan
#print axioms Irr.plan
