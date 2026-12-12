import WheelGap

/-! Join a gap and a stage to the schedule for the remaining orders.
A gap may be empty. Every complete stage advances the starting cut. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


variable {φ r R₁ : ℝ} {b cost : ℕ → ℝ}

def Chain (φ : ℝ) (b cost : ℕ → ℝ) (s H : ℕ) (r : ℝ) : Prop :=
  ∃ (m : ℕ) (t : ℕ → ℕ) (z : ℕ → ℝ),
    t 0 = s ∧ t m = H ∧ z 0 = r ∧ z m = 0 ∧
    (∀ i, i < m → t i ≤ t (i+1)) ∧
    ∀ i, i < m → Segment φ b cost (t i) (t (i+1)) (z i) (z (i+1))

def prepend {β : Type*} (h : β) (v : ℕ → β) : ℕ → β
  | 0 => h
  | n+1 => v n

theorem Chain.cons (l : s ≤ i) (seg : Segment φ b cost s i r R₁)
    (tail : Chain φ b cost i H R₁) : Chain φ b cost s H r := by
  obtain ⟨m,t,z,ht,et,hz,ez,inc,ok⟩ := tail
  refine ⟨m+1,prepend s t,prepend r z,rfl,et,rfl,ez,?_,?_⟩
  · intro k hk
    cases k with
    | zero => exact l.trans_eq ht.symm
    | succ k => exact inc k (Nat.lt_of_succ_lt_succ hk)
  · intro k hk
    cases k with
    | zero =>
      change Segment φ b cost s (t 0) r (z 0)
      rwa [ht,hz]
    | succ k => exact ok k (Nat.lt_of_succ_lt_succ hk)

theorem empty_chain (φ : ℝ) (b cost : ℕ → ℝ) (H : ℕ) : Chain φ b cost H H 0 :=
  ⟨0,fun _ => H,fun _ => 0,rfl,rfl,rfl,rfl,by simp,by simp⟩

theorem Prefix.chain (g : Prefix w n S H) (hp : 1 < φ) (he : φ^2 = φ+1)
    (le : s ≤ H) (pre : Previous S s y) :
    Chain φ (slope w n) (bill (entries S) charge) s H (R φ s y) := by
  suffices aux : ∀ m a d : ℕ, H-a = m → a ≤ H → Previous S a d →
      Chain φ (slope w n) (bill (entries S) charge) a H (R φ a d) from
    aux _ _ _ rfl le pre
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a d hm ha hd
    rcases g.gaps hp he hd with final | ⟨k,u,v,lo,hi,p,gap⟩
    · exact Chain.cons ha (.last ha final) (empty_chain _ _ _ _)
    obtain ⟨start,hdy,ok⟩ := g.next p hd lo hi
    have hv := (g.family.ok v (isLive.mp p.right).1).basic.pos
    have uh := (isLive.mp p.left).2.1.trans hi.le
    refine Chain.cons start (.gap hd.cut start hdy ok gap) ?_
    rcases le_or_gt H (u.1.1+v.1.1) with trunc|full
    · exact Chain.cons uh (.trunc hv p.ord uh trunc (g.pair_data p le_rfl trunc))
        (empty_chain _ _ _ _)
    · have pd := g.pair_data p full.le le_rfl
      have next := p.previous g.family (g.below hi p)
      exact Chain.cons (Nat.le_add_right _ _) (.full hv p.ord pd)
        (ih (H-(u.1.1+v.1.1)) (by omega) _ _ rfl full.le next)

theorem Prefix.schedule (g : Prefix w n S H) (hp : 1 < φ) (he : φ^2 = φ+1) :
    Schedule φ (slope w n) (bill (entries S) charge) H := by
  obtain ⟨m,t,z,ht,et,hz,ez,inc,ok⟩ := g.chain hp he (Nat.zero_le _) (first S)
  refine ⟨m,t,z,ht,et,?_,ez.ge,inc,ok⟩
  rw [hz]
  simp [R,L]

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Chain
#print axioms RationalPower.Wheels.prepend
#print axioms RationalPower.Wheels.Chain.cons
#print axioms RationalPower.Wheels.empty_chain
#print axioms RationalPower.Wheels.Prefix.chain
#print axioms RationalPower.Wheels.Prefix.schedule
