import WindowOrders
import Mathlib.Data.Set.Function
import Mathlib.Order.Interval.Set.Nat

/-!
The sorted prefix and suffix ranks of one admissible pattern. Indices 0
and m+1 are sentinels. A cut z selects exactly the ranks at most z.
-/

namespace PackingCutoff

structure Frame (m r : ℕ) where
  pos : ℕ → ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  stride : 0 < r
  bij : Set.BijOn pos (Set.Icc 1 (m+r)) (Set.Iio (m+r))
  pzero : p 0 = 0
  qzero : q 0 = 0
  ptop : p (m+1) = m+r+1
  qtop : q (m+1) = m+r+1
  pinc : ∀ i ≤ m, p i < p (i+1)
  qinc : ∀ i ≤ m, q i < q (i+1)
  step : ∀ i, 1 ≤ i → i ≤ m → pos (q i) = pos (p i) + r

def Represents {m r : ℕ} (F : Frame m r) (π : Perm (m+r)) : Prop :=
  ∀ x < m+r, F.pos (rank π x) = x

/-- An index of the interval of a cut among sorted ranks. -/
def InGap (s : ℕ → ℕ) (i z : ℕ) : Prop := s i ≤ z ∧ z < s (i+1)

namespace Frame

variable {m r : ℕ} (F : Frame m r)

def Starts (a : ℕ) : Prop := a ≤ m ∧ F.q a + 2 ≤ F.q (a+1)

def Ends (c : ℕ) : Prop := c ≤ m ∧ F.p c + 2 ≤ F.p (c+1)

def Edge (a h z : ℕ) : Prop :=
  a ≤ m ∧ h ≤ m ∧ InGap F.p a z ∧ InGap F.q h z

def Trace (t : ℕ) (g z : ℕ → ℕ) : Prop :=
  F.Starts (g 0) ∧ F.Ends (g t) ∧
    ∀ i < t, F.Edge (g i) (g (i+1)) (z (i+1))

def Walk (t : ℕ) : Prop := ∃ g z, F.Trace t g z

def First (t : ℕ) : Prop :=
  0 < t ∧ F.Walk t ∧ ∀ u, 0 < u → u < t → ¬ F.Walk u

/-- The strict increase estimate also records unused ranks. -/
theorem climb {s : ℕ → ℕ} (hs : ∀ i ≤ m, s i < s (i+1))
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ m+1) : s i + (j-i) ≤ s j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h₁ := ih (by omega)
    have h₂ := hs j (by omega)
    omega

theorem p_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m+1) : F.p i ≤ F.p j := by
  have := climb F.pinc h hj
  omega

theorem q_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m+1) : F.q i ≤ F.q j := by
  have := climb F.qinc h hj
  omega

theorem p_bounds {i : ℕ} (hi : i ≤ m+1) : i ≤ F.p i ∧ F.p i ≤ i+r := by
  have h₁ := climb F.pinc (Nat.zero_le i) hi
  have h₂ := climb F.pinc hi le_rfl
  rw [F.pzero] at h₁
  rw [F.ptop] at h₂
  omega

theorem q_bounds {i : ℕ} (hi : i ≤ m+1) : i ≤ F.q i ∧ F.q i ≤ i+r := by
  have h₁ := climb F.qinc (Nat.zero_le i) hi
  have h₂ := climb F.qinc hi le_rfl
  rw [F.qzero] at h₁
  rw [F.qtop] at h₂
  omega

theorem gap_index {s : ℕ → ℕ} (hs : ∀ i ≤ m, s i < s (i+1))
    {i z : ℕ} (hi : i ≤ m) (hg : InGap s i z) (j : ℕ) (hj : j ≤ m+1) :
    s j ≤ z ↔ j ≤ i := by
  obtain ⟨hl, hu⟩ := hg
  constructor
  · intro he
    by_contra hn
    have := climb hs (by omega : i+1 ≤ j) hj
    omega
  · intro he
    have := climb hs he (by omega : i ≤ m+1)
    omega

theorem gap_unique {s : ℕ → ℕ} (hs : ∀ i ≤ m, s i < s (i+1))
    {i j z : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : InGap s i z) (k : InGap s j z) :
    i = j :=
  le_antisymm ((gap_index hs hj k i (by omega)).mp h.1)
    ((gap_index hs hi h j (by omega)).mp k.1)

private theorem interval_exists {s : ℕ → ℕ} (h₀ : s 0 = 0) (j z : ℕ) (hz : z < s j) :
    ∃ i < j, InGap s i z := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : z < s j
    · obtain ⟨i, hi, h⟩ := ih hj
      exact ⟨i, by omega, h⟩
    · exact ⟨j, by omega, le_of_not_gt hj, hz⟩

theorem prefix_gap {z : ℕ} (hz : z ≤ m+r) : ∃ i ≤ m, InGap F.p i z := by
  obtain ⟨i, hi, h⟩ := interval_exists F.pzero (m+1) z (by rw [F.ptop]; omega)
  exact ⟨i, by omega, h⟩

theorem suffix_gap {z : ℕ} (hz : z ≤ m+r) : ∃ i ≤ m, InGap F.q i z := by
  obtain ⟨i, hi, h⟩ := interval_exists F.qzero (m+1) z (by rw [F.qtop]; omega)
  exact ⟨i, by omega, h⟩

theorem edge_bound {a b z : ℕ} (h : F.Edge a b z) : z ≤ m+r := by
  have ha := h.1
  have hp := F.p_bounds (by omega : a+1 ≤ m+1)
  have hz := h.2.2.1.2
  omega

end Frame
end PackingCutoff

#print axioms PackingCutoff.Frame.climb
#print axioms PackingCutoff.Frame.p_mono
#print axioms PackingCutoff.Frame.q_mono
#print axioms PackingCutoff.Frame.p_bounds
#print axioms PackingCutoff.Frame.q_bounds
#print axioms PackingCutoff.Frame.gap_index
#print axioms PackingCutoff.Frame.gap_unique
#print axioms PackingCutoff.Frame.prefix_gap
#print axioms PackingCutoff.Frame.suffix_gap
#print axioms PackingCutoff.Frame.edge_bound
