import ThetaIntervals

/-! Period propagation on zero-based half-open intervals. -/
namespace ThetaWords

variable {α : Type*} {w : ℕ → α} {l r i j p q g : ℕ}

theorem Run.multiple (hp : Run w l r p) (hd : p ∣ q) : Run w l r q := by
  rcases hd with ⟨m, rfl⟩
  induction m with
  | zero => intro k _ _; simp
  | succ m ih =>
    rw [Nat.mul_succ]
    intro k hl hr
    rw [← Nat.add_assoc] at hr ⊢
    exact (ih k hl (by omega)).trans (hp _ (by omega) hr)

private theorem diff_period (hp : Run w l r p) (hq : Run w l r q) (h : p ≤ q)
    (hlen : l + p + q ≤ r) : Run w l r (q - p) := by
  intro k hlo hhi
  by_cases hk : k + q < r
  · have ha := hp (k + (q - p)) (by omega) (by omega)
    rw [show k + (q - p) + p = k + q by omega] at ha
    exact (hq k hlo hk).trans ha.symm
  · have ha := hp (k - p) (by omega) (by omega)
    have hb := hq (k - p) (by omega) (by omega)
    rw [show k - p + p = k by omega] at ha
    rw [show k - p + q = k + (q - p) by omega] at hb
    exact ha.symm.trans hb

/-- The length p + q version of the Fine–Wilf bound. -/
theorem Run.fine {p q : ℕ} (hp : Run w l r p) (hq : Run w l r q) (hlen : l + p + q ≤ r) :
    Run w l r (Nat.gcd p q) := by
  by_cases hz : p = 0
  · simpa [hz] using hq
  by_cases hqz : q = 0
  · simpa [hqz] using hp
  rcases le_total p q with h | h
  · rw [← Nat.gcd_sub_self_right h]
    exact Run.fine hp (diff_period hp hq h hlen) (by omega)
  · rw [← Nat.gcd_sub_self_left h]
    exact Run.fine (diff_period hq hp h (by omega)) hq (by omega)
termination_by p + q
decreasing_by all_goals omega

theorem Run.glue (hp : Run w l j p) (hq : Run w i r p) (hlen : i + p ≤ j) :
    Run w l r p := by
  intro k hl hr
  by_cases h : k < i
  · exact hp k hl (by omega)
  · exact hq k (by omega) hr

/-- A period dividing p on one complete block of a p-periodic word
propagates through the word in both directions. -/
theorem Run.extend {i j : ℕ} (hp : Run w l r p) (hg : Run w i j g) (hd : g ∣ p)
    (hli : l ≤ i) (hjr : j ≤ r) (hlen : i + p ≤ j) (hpos : 0 < p) :
    Run w l r g := by
  have hgp := Nat.le_of_dvd hpos hd
  have hg0 : 0 < g := by
    by_contra hz
    have : g = 0 := by omega
    simp [this] at hd
    omega
  have rest := hg.multiple (Nat.dvd_sub hd (dvd_refl g))
  by_cases ha : l < i
  · have hl : Run w (i - 1) j g := by
      intro k h1 h2
      by_cases hi : k < i
      · have he := rest (k + g) (by omega) (by omega)
        rw [show k + g + (p - g) = k + p by omega] at he
        exact (hp k (by omega) (by omega)).trans he.symm
      · exact hg k (by omega) h2
    exact Run.extend hp hl hd (by omega) hjr (by omega) hpos
  by_cases hb : j < r
  · have hr : Run w i (j + 1) g := by
      intro k h1 h2
      by_cases hj : k + g < j
      · exact hg k h1 hj
      · have he := rest (j - p) (by omega) (by omega)
        have hf := hp (j - p) (by omega) (by omega)
        rw [show j - p + (p - g) = k by omega] at he
        rw [show j - p + p = k + g by omega] at hf
        exact he.symm.trans hf
    exact Run.extend hp hr hd hli (by omega) (by omega) hpos
  exact hg.restrict (by omega) (by omega)
termination_by i - l + (r - j)
decreasing_by all_goals omega

end ThetaWords

#print axioms ThetaWords.Run.multiple
#print axioms ThetaWords.Run.fine
#print axioms ThetaWords.Run.glue
#print axioms ThetaWords.Run.extend
