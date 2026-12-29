import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

private theorem split_delta (Q : List ℕ) (e : ℕ) :
    (delta Q e).sum = (Q.map (fun r : ℕ => (r : ℤ) - 2)).sum - 2 * (e : ℤ) := by
  induction Q with
  | nil =>
    change (List.replicate e (-2 : ℤ)).sum = (0 : ℤ) - 2 * (e : ℤ)
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [List.replicate_succ, List.sum_cons]
      omega
  | cons r Q ih =>
    change (((r : ℤ) - 2) :: delta Q e).sum = _
    rw [List.sum_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- Separate the singletons and record their contribution to the balance. -/
private theorem split_ones (Q : List ℕ) (good : Good (Q : Parts)) :
    ∃ (R : List ℕ) (x : ℕ), (Q : Parts) = (R : Parts) + ↑(List.replicate x 1) ∧
      (∀ r ∈ R, 2 ≤ r) ∧
      (Q.map (fun r : ℕ => (r : ℤ) - 2)).sum =
        (((R.map (fun r => r - 2)).sum : ℕ) : ℤ) - (x : ℤ) := by
  induction Q with
  | nil => exact ⟨[], 0, rfl, by simp, by simp⟩
  | cons r Q ih =>
    change Good (r ::ₘ (Q : Parts)) at good
    have hr := good r (Multiset.mem_cons_self _ _)
    obtain ⟨R, x, he, hR, hs⟩ := ih (fun s h => good s (Multiset.mem_cons_of_mem h))
    by_cases h : r = 1
    · subst r
      refine ⟨R, x+1, ?_, hR, ?_⟩
      · rw [List.replicate_succ, ← Multiset.cons_coe, ← Multiset.cons_coe,
          Multiset.add_cons, he]
      · rw [List.map_cons, List.sum_cons]
        omega
    · refine ⟨r :: R, x, ?_, ?_, ?_⟩
      · rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, he]
      · intro s hmem
        rcases List.mem_cons.mp hmem with rfl | hm
        · omega
        · exact hR s hm
      · simp only [List.map_cons, List.sum_cons]
        omega

theorem split_prefix (a b e : ℕ) (Q : List ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b) (ba : b ≤ a)
    (good : Good (Q : Parts)) (balance : ((a-1 : ℕ) : ℤ) + (delta Q e).sum = -1) :
    (∃ (X Y : List ℕ) (f g : ℕ), (Q : Parts) = (X : Parts) + (Y : Parts) ∧ e = f+g ∧
      ((b-1 : ℕ) : ℤ) + (delta X f).sum = -1 ∧
      ((a-1 : ℕ) : ℤ) + (delta Y g).sum = ((b-1 : ℕ) : ℤ)) ∨
    (4 ≤ a ∧ a % 2 = 0 ∧ ∃ j : ℕ, (delta Q j).sum = 0 ∧
      Q.length + j + (a-2)/2 = Q.length + e - 1) := by
  obtain ⟨R, x, hparts, hR, hsum⟩ := split_ones Q good
  rw [split_delta] at balance
  have heq : 2 * e + x = a + (R.map (fun r => r - 2)).sum := by omega
  suffices (∃ (X Y : List ℕ) (g : ℕ), (Q : Parts) = (X : Parts) + (Y : Parts) ∧
      g ≤ e ∧ (delta Y g).sum = (b : ℤ) - a) ∨ (4 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * e) by
    rcases this with ⟨X, Y, g, hp, hg, hy⟩ | ⟨ha4, hev, hle⟩
    · rw [Multiset.coe_add] at hp
      have hs := ((Multiset.coe_eq_coe.mp hp).map (fun r : ℕ => (r : ℤ) - 2)).sum_eq
      rw [List.map_append, List.sum_append] at hs
      rw [split_delta] at hy
      left
      refine ⟨X, Y, e-g, g, hp, by omega, ?_, ?_⟩ <;> rw [split_delta] <;> omega
    · right
      refine ⟨ha4, hev, e - a/2, ?_, by omega⟩
      rw [split_delta]
      omega
  rcases BobTransfer.transfer a b x e R ha hb ba hR heq with
    ⟨u, hu, g, hg, hcost⟩ | ⟨r, hr, _, g, hg, hcost⟩ | ⟨hx, hev, ha4, _⟩
  · left
    refine ⟨R ++ List.replicate (x-u) 1, List.replicate u 1, g, ?_, hg, ?_⟩
    · rw [← Multiset.coe_add, add_assoc, Multiset.coe_add, ← List.replicate_add,
        Nat.sub_add_cancel hu, hparts]
    · have hs : ((List.replicate u 1 : List ℕ).map (fun r : ℕ => (r : ℤ) - 2)).sum =
          -(u : ℤ) := by
        simp [List.sum_replicate]
      rw [split_delta, hs]
      omega
  · left
    refine ⟨R.erase r ++ List.replicate x 1, [r], g, ?_, hg, ?_⟩
    · have hp := Multiset.coe_eq_coe.mpr (List.perm_cons_erase hr)
      rw [hparts, hp, ← Multiset.cons_coe, Multiset.cons_add, ← Multiset.coe_add,
        ← Multiset.cons_coe, Multiset.add_cons, Multiset.coe_nil, add_zero]
    · have hr2 := hR r hr
      rw [split_delta, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      omega
  · exact Or.inr ⟨ha4, hev, by omega⟩


end BobGame
