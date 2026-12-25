import VoteModel
import Mathlib.Algebra.Module.BigOperators

namespace RigidVote

variable {r n : ℕ}

theorem total_mass {D : Type*} [AddCommMonoid D] (w : Grid r → D)
    (A : Fin n → Panel r) :
    (∑ i, ∑ p ∈ A i, w p) = ∑ p, tally A p • w p := by
  have h (i : Fin n) : (∑ p ∈ A i, w p) = ∑ p, if p ∈ A i then w p else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold tally
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hp : p ∈ A a <;> simp [hp]

theorem balanced {D : Type*} [AddCommMonoid D] (w : Grid r → D)
    {A B : Fin n → Panel r} (h : ∀ p, tally A p = tally B p) :
    (∑ i, ∑ p ∈ A i, w p) = ∑ i, ∑ p ∈ B i, w p := by
  rw [total_mass, total_mass, funext h]

theorem row_count (p : Grid r) : tally row p = 1 := by
  simp [tally, row, eq_comm (a := p.1)]

theorem column_count (p : Grid r) : tally col p = 1 := by
  simp [tally, col, eq_comm (a := p.2)]

theorem same_weight {D : Type*} [AddCommMonoid D] [PartialOrder D]
    [IsOrderedCancelAddMonoid D] (x y : Fin n → D) (t : D)
    (h : ∑ j, x j = ∑ j, y j)
    (hx : ∀ j, t ≤ x j) (hy : ∀ j, y j ≤ t) :
    (∀ j, x j = t) ∧ ∀ j, y j = t := by
  have left : ∀ j ∈ (Finset.univ : Finset (Fin n)), t ≤ x j := fun j _ => hx j
  have right : ∀ j ∈ (Finset.univ : Finset (Fin n)), y j ≤ t := fun j _ => hy j
  have eq : (∑ _j : Fin n, t) = ∑ j, x j :=
    le_antisymm (Finset.sum_le_sum left) (h.le.trans (Finset.sum_le_sum right))
  exact ⟨fun j => ((Finset.sum_eq_sum_iff_of_le (f := fun _ => t) left).mp
    eq j (Finset.mem_univ _)).symm, fun j => (Finset.sum_eq_sum_iff_of_le
    (g := fun _ => t) right).mp (h.symm.trans eq.symm) j (Finset.mem_univ _)⟩

private theorem covered {A B : Fin n → Panel r} (h : ∀ p, tally A p = tally B p)
    {a : Fin n} {p : Grid r} (ha : p ∈ A a) : ∃ j, p ∈ B j := by
  by_contra! none
  have hb : tally B p = 0 := by simp [tally, none]
  have ta := (h p).trans hb
  unfold tally at ta
  have ea := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Nat.zero_le (if p ∈ A j then 1 else 0))).mp ta a (Finset.mem_univ _)
  simp [ha] at ea

/-- Every column must occur on the right, just from coverage of a single row. -/
theorem columns_needed {A B : Fin n → Panel r} {i : Fin r}
    (h : ∀ p, tally A p = tally B p) (ha : ∃ a, A a = row i)
    (hb : ∀ b, (∃ k, B b = row k) ∨ ∃ j, B b = col j)
    (hn : ∀ b, B b ≠ row i) : r ≤ n := by
  obtain ⟨a,eq⟩ := ha
  have present (j : Fin r) : ∃ b, B b = col j := by
    obtain ⟨b,hit⟩ := covered h (a := a) (p := (i,j)) (by simp [eq, row])
    rcases hb b with ⟨k,hk⟩|⟨k,hk⟩
    · have e : i = k := by simpa [hk, row] using hit
      exact (hn b (e.symm ▸ hk)).elim
    · have e : j = k := by simpa [hk, col] using hit
      exact ⟨b, e.symm ▸ hk⟩
  choose f hf using present
  have hinj : Function.Injective f := by
    intro j k ej
    have eqc : col j = col k := by rw [← hf, ← hf, ej]
    have hs : (i,j) ∈ col k := by rw [← eqc]; simp [col]
    simpa [col] using hs
  simpa using Fintype.card_le_of_injective f hinj

end RigidVote

#print axioms RigidVote.total_mass
#print axioms RigidVote.balanced
#print axioms RigidVote.row_count
#print axioms RigidVote.column_count
#print axioms RigidVote.same_weight
#print axioms RigidVote.columns_needed
