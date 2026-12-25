import OctalFacts

namespace HeapBudget

variable {G : Type*} [AddCommGroup G] [PartialOrder G] {A : ℕ → G} {up : G}

/-- For the induction, keep both conclusions for every earlier large heap. -/
def earlier (A : ℕ → G) (up : G) (h : ℕ) : Prop :=
  ∀ k : ℕ, 47 ≤ k → k < h → 0 ≤ A k ∧ ¬ A k ≤ up

namespace HeapFacts

theorem upNonneg (F : HeapFacts A up) : 0 ≤ up := by
  simpa using F.bound 0

theorem earlierNonneg (F : HeapFacts A up) {h k : ℕ} (ih : earlier A up h)
    (hk : 1 ≤ k) (hlt : k < h) (h6 : k ≠ 6) (hf : ¬ fuzzySize k) : 0 ≤ A k := by
  by_cases hs : k ≤ 46
  · by_cases h12 : k = 12
    · rw [h12, F.eqTwelve]
    exact (F.positive hk hs h6 h12 hf).le
  exact (ih k (by omega) hlt).1

theorem earlierWin (F : HeapFacts A up) {h k : ℕ} (ih : earlier A up h)
    (hk : 1 ≤ k) (hlt : k < h) (h6 : k ≠ 6) (h12 : k ≠ 12) : ¬ A k ≤ 0 := by
  by_cases hs : k ≤ 46
  · by_cases hf : fuzzySize k
    · exact (F.fuzzy hf).2
    exact (F.positive hk hs h6 h12 hf).not_ge
  exact fun ha => (ih k (by omega) hlt).2 (ha.trans F.upNonneg)

variable [IsOrderedAddMonoid G]

theorem splitThree (F : HeapFacts A up) {h : ℕ} (hh : 5 ≤ h)
    (ha : 0 ≤ A (h - 4)) : ¬ A h ≤ up := by
  intro hl
  apply F.leftSplit (h := h) (i := 3) (j := h - 4) (by decide) (by omega) (by omega)
  rw [F.eqThree]
  exact hl.trans (le_add_of_nonneg_right ha)

theorem earlierSixPair (F : HeapFacts A up) {h y : ℕ} (ih : earlier A up h)
    (hy : 39 ≤ y) (hlt : y < h) : ¬ A 6 + A y ≤ 0 := by
  by_cases hs : y ≤ 46
  · exact F.sixPair hy hs
  intro ha
  have hb : 0 ≤ up + A 6 := by simpa only [one_nsmul] using F.bound 1
  rw [add_comm] at ha
  exact (ih y (by omega) hlt).2 (le_of_add_le_add_right (ha.trans hb))

theorem orderedPair (F : HeapFacts A up) {h x y : ℕ} (ih : earlier A up h)
    (hx : 1 ≤ x) (hle : x ≤ y) (hs : 45 ≤ x + y) (hy : y < h) : ¬ A x + A y ≤ 0 := by
  by_cases h6 : x = 6
  · subst x
    exact F.earlierSixPair ih (by omega) hy
  by_cases fx : fuzzySize x
  · by_cases fy : fuzzySize y
    · exact F.fuzzyPair fx fy hle hs
    have hn := F.earlierNonneg ih (hx.trans hle) hy (by omega) fy
    have hw := F.earlierWin ih hx (by omega) h6 (fuzzySize_small fx).2.1
    exact fun ha => hw ((le_add_of_nonneg_right hn).trans ha)
  have hn := F.earlierNonneg ih hx (by omega) h6 fx
  have hw := F.earlierWin ih (hx.trans hle) hy (by omega) (by omega)
  exact fun ha => hw ((le_add_of_nonneg_left hn).trans ha)

/-- Strong induction on heap size using both players' legal moves. -/
theorem large (F : HeapFacts A up) {h : ℕ} (hh : 47 ≤ h) : 0 ≤ A h ∧ ¬ A h ≤ up := by
  induction h using Nat.strong_induction_on with
  | h h prev =>
    have ih : earlier A up h := fun k hk hlt => prev k hlt hk
    constructor
    · apply F.rightNonneg (by omega)
      · exact F.earlierWin ih (by omega) (by omega) (by omega) (by omega)
      intro i j hi hj he
      rcases le_total i j with hle | hle
      · exact F.orderedPair ih hi hle (by omega) (by omega)
      rw [add_comm]
      exact F.orderedPair ih hj hle (by omega) (by omega)
    by_cases h50 : h = 50
    · exact F.comparison (by unfold comparisonSize; omega)
    apply F.splitThree (by omega)
    apply F.earlierNonneg ih (by omega) (by omega) (by omega)
    intro hf
    exact h50 (by have := (fuzzySize_small hf).2.2 (by omega); omega)

theorem win (F : HeapFacts A up) {h : ℕ} (hh : 1 ≤ h) (h6 : h ≠ 6) (h12 : h ≠ 12) :
    ¬ A h ≤ 0 := by
  exact F.earlierWin (h := h + 1) (fun _ hk _ => F.large hk) hh (by omega) h6 h12

theorem negative (F : HeapFacts A up) {h : ℕ} (hh : 1 ≤ h) : A h < 0 ↔ h = 6 := by
  constructor
  · intro hn
    by_contra h6
    by_cases h12 : h = 12
    · exact hn.ne (h12 ▸ F.eqTwelve)
    exact F.win hh h6 h12 hn.le
  rintro rfl
  exact F.negSix

theorem zero_iff (F : HeapFacts A up) {h : ℕ} (hh : 1 ≤ h) : A h = 0 ↔ h = 12 := by
  constructor
  · intro hz
    by_contra h12
    have h6 : h ≠ 6 := fun e => ((F.negative hh).mpr e).ne hz
    exact F.win hh h6 h12 hz.le
  rintro rfl
  exact F.eqTwelve

theorem small (F : HeapFacts A up) {h : ℕ} (hh : 1 ≤ h) (hp : 0 < A h)
    (hd : A h + A h ≤ up) : h = 18 ∨ h = 24 := by
  have hu : A h < up := (lt_add_of_pos_right (A h) hp).trans_le hd
  by_cases hs : 47 ≤ h
  · exact ((F.large hs).2 hu.le).elim
  by_cases hc : comparisonSize h
  · exact (F.comparison hc hu.le).elim
  have h3 : h ≠ 3 := by rintro rfl; exact hu.ne F.eqThree
  have h9 : h ≠ 9 := by rintro rfl; exact hu.ne F.eqNine
  have h6 : h ≠ 6 := by rintro rfl; exact hp.not_ge F.negSix.le
  have h12 : h ≠ 12 := by rintro rfl; exact hp.ne F.eqTwelve.symm
  have h30 : h ≠ 30 := by rintro rfl; exact F.twiceThirty hd
  have hf : ¬ fuzzySize h := fun hN => (F.fuzzy hN).1 hp.le
  by_contra he
  obtain ⟨h5, hne, hn⟩ := finiteSplit hh (by omega) hf hc h3 h6 h9 h12
    (by omega) (by omega) h30
  have ha := F.earlierNonneg (h := h) (fun _ hk _ => F.large hk) (by omega) (by omega) hne hn
  exact F.splitThree h5 ha hu.le

end HeapFacts

end HeapBudget

#print axioms HeapBudget.earlier
#print axioms HeapBudget.HeapFacts.upNonneg
#print axioms HeapBudget.HeapFacts.earlierNonneg
#print axioms HeapBudget.HeapFacts.earlierWin
#print axioms HeapBudget.HeapFacts.splitThree
#print axioms HeapBudget.HeapFacts.earlierSixPair
#print axioms HeapBudget.HeapFacts.orderedPair
#print axioms HeapBudget.HeapFacts.large
#print axioms HeapBudget.HeapFacts.win
#print axioms HeapBudget.HeapFacts.negative
#print axioms HeapBudget.HeapFacts.zero_iff
#print axioms HeapBudget.HeapFacts.small
