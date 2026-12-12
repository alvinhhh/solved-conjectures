import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic

namespace PaleyDice

private theorem positive_cut (m : ℕ) (h : ℤ) (H : ℕ → ℤ) (hm : m % 2 = 1)
    (hh : 0 < h) (h0 : H 0 = 0)
    (hstep : ∀ k < m, H (k+1) = H k + 1 ∨ H (k+1) = H k - 1)
    (hend : H m = h ∨ (H m = 3*h ∧ H (m/2) = 0)) :
    ∃ t ≤ m, H t = h ∧ H (m-t) < h := by
  rcases hend with he | ⟨he, ha⟩
  · refine ⟨m, le_rfl, he, ?_⟩
    rw [Nat.sub_self, h0]
    exact hh
  have parity : ∀ k ≤ m, H k % 2 = (k : ℤ) % 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have := ih (by omega)
      have hs := hstep k hk
      omega
  let P (x : ℕ) := m/2 ≤ x ∧ (h ≤ H x ∨ h ≤ H (m-x))
  have hfinal : P m := ⟨by omega, Or.inl (by omega)⟩
  have hsome : ∃ x, P x := ⟨m, hfinal⟩
  let u := Nat.find hsome
  have hu : m/2 ≤ u ∧ (h ≤ H u ∨ h ≤ H (m-u)) := Nat.find_spec hsome
  have hum : u ≤ m := Nat.find_min' hsome hfinal
  have hbound : H u ≤ h ∧ H (m-u) ≤ h := by
    by_cases hx : u = m/2
    · have hz : H u = 0 := by rw [hx, ha]
      have hs := hstep u (by omega)
      rw [show m-u = u+1 by omega]
      omega
    have hprior : ¬P (u-1) := Nat.find_min hsome (show u-1 < u by omega)
    dsimp only [P] at hprior
    have hs := hstep (u-1) (by omega)
    have ht := hstep (m-u) (by omega)
    rw [show u-1+1 = u by omega] at hs
    rw [show m-(u-1) = m-u+1 by omega] at hprior
    omega
  have hupar := parity u hum
  have hvpar := parity (m-u) (by omega)
  by_cases hx : H u = h
  · exact ⟨u, hum, hx, by omega⟩
  · refine ⟨m-u, by omega, by omega, ?_⟩
    rw [show m-(m-u) = u by omega]
    omega

/-- An odd length walk and its reflection cannot both hit the same level at
the first crossing. The sign of the desired level can be arbitrary. -/
theorem choose_cut (m : ℕ) (h : ℤ) (H : ℕ → ℤ) (hm : m % 2 = 1)
    (hh : h ≠ 0) (h0 : H 0 = 0)
    (hstep : ∀ k < m, H (k+1) = H k + 1 ∨ H (k+1) = H k - 1)
    (hend : H m = h ∨ (H m = 3*h ∧ H (m/2) = 0)) :
    ∃ t ≤ m, H t = h ∧ ((0 < h ∧ H (m-t) < h) ∨ (h < 0 ∧ h < H (m-t))) := by
  rcases (show h < 0 ∨ 0 < h by omega) with hneg | hpos
  · have step : ∀ k < m, -H (k+1) = -H k + 1 ∨ -H (k+1) = -H k - 1 := by
      intro k hk
      have := hstep k hk
      omega
    obtain ⟨t, ht, hx, hy⟩ := positive_cut m (-h) (fun k => -H k) hm
      (by omega) (by omega) step (by omega)
    exact ⟨t, ht, by omega, Or.inr ⟨hneg, by omega⟩⟩
  · obtain ⟨t, ht, hx, hy⟩ := positive_cut m h H hm hpos h0 hstep hend
    exact ⟨t, ht, hx, Or.inl ⟨hpos, hy⟩⟩

end PaleyDice

#print axioms PaleyDice.choose_cut
