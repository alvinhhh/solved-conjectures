import PowerSegment

/-! An ordered partition of the increasing prefix. A segment carries only
the data for its two endpoints and the local estimates inside its range. -/
namespace RationalPower.Balance

def Schedule (φ : ℝ) (b cost : ℕ → ℝ) (H : ℕ) : Prop :=
  ∃ (m : ℕ) (t : ℕ → ℕ) (r : ℕ → ℝ),
    t 0 = 0 ∧ t m = H ∧ r 0 = 0 ∧ 0 ≤ r m ∧
    (∀ i, i < m → t i ≤ t (i+1)) ∧
    ∀ i, i < m → Segment φ b cost (t i) (t (i+1)) (r i) (r (i+1))

theorem scheduled {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {b cost : ℕ → ℝ} {H D : ℕ}
    (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ b j)
    (hex : isum 0 H (fun j => b j - 1) ≤ (D : ℝ) - H)
    (h : Schedule φ b cost H) :
    isum 0 H cost ≤ c φ * (D : ℝ)^2 := by
  obtain ⟨m,t,r,ht0,htm,hr0,hrm,ht,hseg⟩ := h
  have hw := telescope t r cost (allot φ b) ht (fun i hi => segment_pay hp he (hseg i hi))
  rw [ht0,htm,hr0] at hw
  linarith only [hw,hrm,allocation hp he b hb hex]

end RationalPower.Balance
