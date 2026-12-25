import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Arithmetic transfer lemma for the empty-pool exchange.
`Q` lists the opened parts of size at least two, `x` counts the opened singletons and
`e` counts Alice's pool moves. Only arithmetic is proved here, no game semantics. -/

namespace BobTransfer

private theorem le_excess (Q : List ℕ) (r : ℕ) (hr : r ∈ Q) :
    r - 2 ≤ (Q.map (fun s => s - 2)).sum := by
  induction Q with
  | nil => cases hr
  | cons s Q ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with h | h
    · subst h
      omega
    · have := ih h
      omega

private theorem excess_even (Q : List ℕ) (h : ∀ r ∈ Q, r % 2 = 0) :
    (Q.map (fun s => s - 2)).sum % 2 = 0 := by
  induction Q with
  | nil => rfl
  | cons s Q ih =>
    rw [List.map_cons, List.sum_cons]
    have h1 := h s List.mem_cons_self
    have h2 := ih fun r hr => h r (List.mem_cons_of_mem s hr)
    omega

private theorem half_sum (Q : List ℕ) (h2 : ∀ r ∈ Q, 2 ≤ r) (h : ∀ r ∈ Q, r % 2 = 0) :
    2 * (Q.map (fun s => s / 2)).sum = 2 * Q.length + (Q.map (fun s => s - 2)).sum := by
  induction Q with
  | nil => rfl
  | cons s Q ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h s List.mem_cons_self
    have h3 := h2 s List.mem_cons_self
    have h4 := ih (fun r hr => h2 r (List.mem_cons_of_mem s hr))
      fun r hr => h r (List.mem_cons_of_mem s hr)
    omega

/-- Either singletons and pool moves, or one odd part and pool moves, transfer the
difference `a - b`, or the prefix has no singletons and only even sizes. -/
theorem transfer (a b x e : ℕ) (Q : List ℕ) (ha : 3 ≤ a) (_hb : 1 ≤ b) (_hba : b ≤ a)
    (hQ : ∀ r ∈ Q, 2 ≤ r) (heq : 2 * e + x = a + (Q.map (fun r => r - 2)).sum) :
    (∃ u ≤ x, ∃ f ≤ e, u + 2 * f = a - b) ∨
    (∃ r ∈ Q, r % 2 = 1 ∧ ∃ f ≤ e, 2 * f = a - b + (r - 2)) ∨
    (x = 0 ∧ a % 2 = 0 ∧ 4 ≤ a ∧ ∀ r ∈ Q, r % 2 = 0) := by
  by_cases hx : (a - b) % 2 = 0 ∨ 0 < x
  · left
    by_cases hf : (a - b) / 2 ≤ e
    · exact ⟨(a - b) % 2, by omega, (a - b) / 2, hf, by omega⟩
    · exact ⟨a - b - 2 * e, by omega, e, Nat.le_refl e, by omega⟩
  · right
    by_cases ho : ∃ r ∈ Q, r % 2 = 1
    · left
      obtain ⟨r, hr, hr1⟩ := ho
      have h1 := le_excess Q r hr
      have h2 := hQ r hr
      exact ⟨r, hr, hr1, (a - b + (r - 2)) / 2, by omega, by omega⟩
    · right
      have h : ∀ r ∈ Q, r % 2 = 0 := by
        intro r hr
        have : ¬ r % 2 = 1 := fun h1 => ho ⟨r, hr, h1⟩
        omega
      have h1 := excess_even Q h
      exact ⟨by omega, by omega, by omega, h⟩

/-- In the even case the replacement line has exactly the original prefix cost. -/
theorem even_cost (a e : ℕ) (Q : List ℕ) (ha : 2 ≤ a) (hae : a % 2 = 0)
    (hQ : ∀ r ∈ Q, 2 ≤ r) (hQe : ∀ r ∈ Q, r % 2 = 0)
    (heq : 2 * e = a + (Q.map (fun r => r - 2)).sum) :
    (Q.map (fun r => r / 2)).sum + (a - 2) / 2 = Q.length + e - 1 := by
  have h := half_sum Q hQ hQe
  omega

end BobTransfer

#print axioms BobTransfer.transfer
#print axioms BobTransfer.even_cost
