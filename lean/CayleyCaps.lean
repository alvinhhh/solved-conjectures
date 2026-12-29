import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

namespace CayleyAvoid

variable {α σ : Type*}

/-- A word is accepted if some trajectory follows the enumerated moves from the initial state. -/
def Accepted (moves : σ → Finset (α × σ)) (s : σ) {r : ℕ} (a : Fin r → α) : Prop :=
  ∃ t : Fin (r + 1) → σ, t 0 = s ∧
    ∀ i : Fin r, (a i, t i.succ) ∈ moves (t i.castSucc)

/-- A bound on the total successor weight gives a bound on the number of distinct words.
The sets of words arising from different first moves may overlap. -/
theorem card_accepted_le (moves : σ → Finset (α × σ)) (w : σ → ℕ) (B : ℕ)
    (hw : ∀ s, 1 ≤ w s) (hB : ∀ s, ∑ p ∈ moves s, w p.2 ≤ B * w s)
    {r : ℕ} (s : σ) (A : Finset (Fin r → α)) (hA : ∀ a ∈ A, Accepted moves s a) :
    A.card ≤ w s * B ^ r := by
  classical
  induction r generalizing s with
  | zero =>
    rw [pow_zero, Nat.mul_one]
    refine le_trans ?_ (hw s)
    exact Finset.card_le_one.mpr fun _ _ _ _ => funext fun i => Fin.elim0 i
  | succ r ih =>
    let tails : Finset (Fin r → α) := A.image fun a => Fin.tail a
    let suffixes (q : σ) := tails.filter (Accepted moves q)
    let branch (p : α × σ) : Finset (Fin (r + 1) → α) :=
      (suffixes p.2).image (Fin.cons (α := fun _ : Fin (r + 1) => α) p.1)
    have cover : A ⊆ (moves s).biUnion branch := by
      intro a ha
      obtain ⟨t, ht, hstep⟩ := hA a ha
      let q := t (Fin.succ (0 : Fin (r + 1)))
      have hfirst : (a 0, q) ∈ moves s := by
        rw [← ht]
        exact hstep 0
      refine Finset.mem_biUnion.mpr ⟨(a 0, q), hfirst, ?_⟩
      refine Finset.mem_image.mpr ⟨Fin.tail a, ?_, Fin.cons_self_tail a⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
      exact ⟨Fin.tail t, rfl, fun i => hstep i.succ⟩
    calc
      A.card ≤ ((moves s).biUnion branch).card := Finset.card_le_card cover
      _ ≤ ∑ p ∈ moves s, (branch p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ moves s, w p.2 * B ^ r := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc
          (branch p).card ≤ (suffixes p.2).card := Finset.card_image_le
          _ ≤ w p.2 * B ^ r := ih p.2 (suffixes p.2) fun _ ha => (Finset.mem_filter.mp ha).2
      _ = (∑ p ∈ moves s, w p.2) * B ^ r :=
        (Finset.sum_mul (moves s) (fun p => w p.2) (B ^ r)).symm
      _ ≤ B * w s * B ^ r := Nat.mul_le_mul_right _ (hB s)
      _ = w s * B ^ (r + 1) := by
        rw [Nat.mul_comm B (w s), Nat.mul_assoc, pow_succ, Nat.mul_comm B (B ^ r)]

end CayleyAvoid
