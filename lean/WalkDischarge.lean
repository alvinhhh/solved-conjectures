import WalkCoordinates
import WalkWeights

/-! Give each direction on an edge its endpoint share, increased by ten
for each preceding degree-two vertex. Reversing the edge gives a total of
32. Interior vertices receive exactly 42, independently of the endpoints.
This uses only local identities, even when both endpoints coincide. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {q : α → α → ℝ}
variable {x y z : α}

def credit (G : Graph α) (q : α → α → ℝ) (x y : α) : ℝ :=
  endWeight (G.runLength x y) (G.baseArm q x y) (G.baseArm q y x) + 10 * G.depth x y

def received (G : Graph α) (q : α → α → ℝ) (x : α) : ℝ :=
  ∑ y ∈ G.N x, G.credit q x y

lemma credit_pair (G : Graph α) (q : α → α → ℝ) (x y : α) :
    G.credit q x y + G.credit q y x = 32 := by
  unfold credit
  rw [G.run_reverse y x]
  have h := endWeight_sum (G.runLength x y) (G.baseArm q x y) (G.baseArm q y x)
  unfold runLength at h ⊢
  push_cast at h ⊢
  linarith only [h]

lemma received_total (G : Graph α) (q : α → α → ℝ) :
    ∑ x ∈ G.V, G.received q x = 16*(G.mass G.V:ℝ) := by
  have ex := G.exchange G.V (G.credit q)
  simp_rw [show ∀ v, G.N v ∩ G.V = G.N v from fun v => inter_eq_left.mpr (G.sub v)] at ex
  have h : (∑ x ∈ G.V, G.received q x) + (∑ x ∈ G.V, G.received q x) =
      32*(G.mass G.V:ℝ) := by
    unfold received
    conv_lhs => rhs; rw [ex]
    rw [← sum_add_distrib,G.mass_all]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    simp_rw [credit_pair]
    rw [sum_const,nsmul_eq_mul,D,mul_comm]
  linarith only [h]

lemma Calibrated.received_two (c : G.Calibrated q) (h : G.D x = 2) :
    G.received q x = 42 := by
  obtain ⟨y,z,hne,hp⟩ := card_eq_two.mp h
  obtain ⟨hl,ha,hb⟩ := c.same_run hne hp
  have ht : G.credit q x y = G.credit q z x + 10 := by
    rw [credit,credit,hl,ha,hb,c.short.depth_step hne hp]
    push_cast
    ring
  rw [received,hp,sum_pair hne,ht]
  linarith only [G.credit_pair q z x]

lemma Calibrated.central_weight (c : G.Calibrated q) (hd : 3 ≤ G.D x)
    (hc : central (G.incoming q x)) (y : α) (hy : y ∈ G.N x) :
    6 ≤ G.credit q x y ∧ 6+30*(q y x-0.282) ≤ G.credit q x y ∧
    (G.credit q x y ≤ 12 → 6+44*(q y x-0.282) ≤ G.credit q x y) ∧
    (G.credit q x y = 6 → G.runLength x y = 3 ∧
      central (level (G.runLength x y) (G.baseArm q y x) (G.baseArm q x y))) := by
  obtain ⟨_,hw,he⟩ := c.at_branch hy hd
  have h := (c.path_data hy).middle (he.symm ▸ hc)
  simp only [credit,depth_branch hd,Nat.cast_zero,mul_zero,add_zero,hw]
  exact ⟨h.1,h.2.1,h.2.2.1,fun hc' => ⟨by exact_mod_cast (h.2.2.2 hc').1,(h.2.2.2 hc').2⟩⟩

lemma Calibrated.outer_weight (c : G.Calibrated q) (hd : 3 ≤ G.D x)
    (hc : ¬central (G.incoming q x)) (y : α) (hy : y ∈ G.N x) :
    42*q y x/G.incoming q x ≤ G.credit q x y ∧
    (42*q y x/G.incoming q x = G.credit q x y →
      central (level (G.runLength x y) (G.baseArm q y x) (G.baseArm q x y))) := by
  obtain ⟨_,hw,he⟩ := c.at_branch hy hd
  have h := (c.path_data hy).noncentral (he.symm ▸ hc)
  simp only [credit,depth_branch hd,Nat.cast_zero,mul_zero,add_zero,hw,←he]
  exact h

lemma Calibrated.weight_sum (c : G.Calibrated q) (hx : x ∈ G.V) :
    ∑ y ∈ G.N x, 42*q y x/G.incoming q x = 42 := by
  have h : 0 < G.incoming q x := by linarith only [c.cover x hx]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← mul_sum,← div_eq_mul_inv]
  change 42*G.incoming q x/G.incoming q x = 42
  exact mul_div_cancel_right₀ 42 h.ne'

lemma Calibrated.vertex_bound (c : G.Calibrated q) (x : α) (hx : x ∈ G.V) :
    42 ≤ G.received q x := by
  have h := c.short.many x hx
  by_cases h2 : G.D x = 2
  · exact (c.received_two h2).ge
  have hd : 3 ≤ G.D x := by omega
  by_cases hm : central (G.incoming q x)
  · apply central_total (G.N x) (fun y => q y x) (G.credit q x) hm
    intro y hy
    obtain ⟨a,b,d,_⟩ := c.central_weight hd hm y hy
    exact ⟨a,b,d⟩
  · exact (c.weight_sum hx).ge.trans (sum_le_sum fun y hy => (c.outer_weight hd hm y hy).1)

theorem Calibrated.density (c : G.Calibrated q) :
    21 * G.V.card ≤ 8 * G.mass G.V := by
  have h := sum_le_sum c.vertex_bound
  rw [sum_const,nsmul_eq_mul,received_total] at h
  have hs : 21*(G.V.card:ℝ) ≤ 8*(G.mass G.V:ℝ) := by linarith only [h]
  exact_mod_cast hs

end WalkExtrema.Graph
