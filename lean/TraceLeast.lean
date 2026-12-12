import TraceActive

namespace RationalPower.Circuits

/-- Distinct offsets within a least period determine distinct full blocks. -/
theorem primitive_of_least {α : Type*} (X : ℕ → α) (p : ℕ) (hp : 0 < p)
    (hx : ∀ i, X (i+p) = X i)
    (hmin : ∀ q, 0 < q → q < p → ∃ i, X (i+q) ≠ X i) : Primitive X p := by
  have distinct (a b : ℕ) (hab : a < b) (hb : b < p) :
      block X a p ≠ block X b p := by
    intro he
    have agree (d : ℕ) : X (a + d) = X (b + d) := by
      induction d using Nat.strongRecOn with
      | ind d ih =>
        by_cases hd : d < p
        · exact (block_agree X X a b p).mp he d hd
        · have hprev := ih (d - p) (by omega)
          rw [show a + d = a + (d - p) + p by omega,
            show b + d = b + (d - p) + p by omega, hx, hx]
          exact hprev
    obtain ⟨t, ht⟩ := hmin (b - a) (by omega) (by omega)
    have h := agree (t + p - a)
    rw [show a + (t + p - a) = t + p by omega,
      show b + (t + p - a) = t + (b - a) + p by omega, hx, hx] at h
    exact ht h.symm
  refine ⟨hp, hx, ?_⟩
  intro a b ha hb hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact distinct a b h hb
  · exact (distinct b a h ha).symm

end RationalPower.Circuits
