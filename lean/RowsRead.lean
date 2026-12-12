import RowsRule
import RowsNecessary
import RowsSmall
import RowsConstruct

/-! Two observable thresholds of the bounded suffix tests. -/
namespace TernaryRows

def marked (N : ℕ) (w : Word) (e f : ℕ) : Prop :=
  e ≤ 6*N ∧ f ≤ 96*N ∧ Reject (w ++ test f e)

private theorem down {a b h q d e f g : ℕ} (hfg : f ≤ g) (hg : High a b q h d e g) :
    High a b q h d e f := by
  unfold High at hg ⊢
  exact Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left hfg d)) (a*b)) hg

theorem read_tests {N a b q h d : ℕ} (v : Valid N a b q h d) :
    Record N a b q h d (marked N (start a b q h d)) := by
  have hn := v.large
  have hal := v.a_low
  have hbl := v.b_low
  have hbu := v.b_high
  have hhl := v.h_low
  have hhu := v.h_high
  have hd := v.d_low
  have hh : 0 < h := by omega
  have ha : h < a := by omega
  have hb : 1 < b := by omega
  have need {e f : ℕ} (hp : marked N (start a b q h d) e f) :
      b ≤ 2*e+1 ∧ (b = 2*e+1 → d+f ≤ h) ∧ (a ≤ d+f → High a b q h d e f) := by
    have hr := hp.2.2
    rw [joined] at hr
    exact necessary hh ha hb (by omega) hr
  constructor
  · exact fun _ _ hp => (need hp).1
  · intro e f he
    refine ⟨fun hp => (need hp).2.1 he, fun hf => ⟨by omega, by omega, ?_⟩⟩
    rw [joined]
    exact small_reject ha hf (by omega) (by omega) he
  · intro e f he he'
    obtain ⟨r,hr,ha',hpr,hnr⟩ := peak v he
    constructor
    · rintro ⟨g,hg,hp⟩
      by_cases hag : a ≤ d+g
      · exact down hg ((need hp).2.2 hag)
      · exact down (by omega : f ≤ r) hpr
    · intro hp
      have hfr : f ≤ r := by
        by_contra hf
        exact hnr (down (by omega : r+1 ≤ f) hp)
      refine ⟨r,hfr,he',hr,?_⟩
      rw [joined]
      exact large_reject (by omega) ha ha' hpr

end TernaryRows
