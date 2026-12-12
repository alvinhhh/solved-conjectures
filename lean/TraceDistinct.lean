import PowerBasic

namespace RationalPower.Circuits

def First {α : Type*} [LinearOrder α] (X : ℕ → α) (p : ℕ) : Prop :=
  ∀ q, 0 < q → q < p → ∃ m < p, (∀ t < m, X t = X (q + t)) ∧ X m < X (q + m)

private lemma same_period {α : Type*} {X Y : ℕ → α} {p s : ℕ}
    (hp : 0 < p) (hx : ∀ i, X (i + p) = X i) (hy : ∀ i, Y (i + p) = Y i)
    (hag : ∀ t < p, X t = Y (s + t)) (t : ℕ) : X t = Y (s + t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < p
    · exact hag t ht
    · rw [show t = t - p + p by omega, hx, ← Nat.add_assoc, hy]
      exact ih (t - p) (by omega)

theorem separate {α : Type*} [LinearOrder α] {X Y : ℕ → α} {p q j : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hj : p ≤ j)
    (hx : ∀ i, X (i + p) = X i) (hy : ∀ i, Y (i + q) = Y i)
    (hfirst : First X p) (hne : ∀ s, ∃ t, X t ≠ Y (s + t)) (s : ℕ) :
    block X 0 (j + 1) ≠ block Y s (j + 1) := by
  intro he
  have hag : ∀ t < p, X t = Y (s + t) := by
    intro t ht
    simpa only [Nat.zero_add] using (block_agree X Y 0 s (j + 1)).mp he t (by omega)
  rcases hqp.eq_or_lt with h | h
  · subst q
    obtain ⟨t, ht⟩ := hne s
    exact ht (same_period hp hx hy hag t)
  obtain ⟨m, _, hbefore, hstrict⟩ := hfirst q hq h
  have hlow : p - q ≤ m := by
    by_contra hsmall
    apply hstrict.ne
    rw [hag m (by omega), hag (q + m) (by omega), show s + (q + m) = s + m + q by omega, hy]
  -- The first mismatch lies in the wrapped part of the rotation by q.
  -- Reading that part from zero reverses the comparison for the complementary rotation.
  let r := m - (p - q)
  have hm : m = p - q + r := by unfold r; omega
  have hwrap (a : ℕ) : X (q + (p - q + a)) = X a := by
    rw [show q + (p - q + a) = a + p by omega, hx]
  have hearly (a : ℕ) (ha : a < r) : X a = X (p - q + a) := by
    have h' := hbefore (p - q + a) (by omega)
    rw [hwrap] at h'
    exact h'.symm
  rw [hm, hwrap] at hstrict
  obtain ⟨l, _, hinit, hlt⟩ := hfirst (p - q) (by omega) (by omega)
  rcases lt_trichotomy l r with hl | hl | hl
  · exact hlt.ne (hearly l hl)
  · rw [hl] at hlt
    exact (not_lt_of_ge hlt.le) hstrict
  · exact hstrict.ne (hinit r hl).symm

end RationalPower.Circuits
