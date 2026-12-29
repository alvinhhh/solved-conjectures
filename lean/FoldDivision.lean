import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace FoldGap

variable {ι : Type} [Fintype ι]

private def splitCoords (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    (ι → ℕ) ≃ ((i : ι) → Fin (d i)) × (ι → ℕ) where
  toFun f := (fun i => ⟨f i % d i, Nat.mod_lt _ (hd i)⟩, fun i => f i / d i)
  invFun p i := (p.1 i).val + d i * p.2 i
  left_inv f := funext fun i => Nat.mod_add_div (f i) (d i)
  right_inv p := by
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => ?_)
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (p.1 i).isLt)
    · dsimp only
      rw [Nat.add_mul_div_left _ _ (hd i), Nat.div_eq_of_lt (p.1 i).isLt, Nat.zero_add]

/-- Each quotient unit contributes exactly L to the weighted sum. -/
noncomputable def weightedEquiv (w : ι → ℕ) {L : ℕ} (hL : 0 < L)
    (hw : ∀ i, w i ∣ L) (base n : ℕ) :
    {f : ι → ℕ // base + ∑ i, w i * f i = n} ≃
      Σ t : ((i : ι) → Fin (L / w i)),
        {u : ι → ℕ // base + (∑ i, w i * (t i).val) + L * (∑ i, u i) = n} := by
  have hd (i : ι) : 0 < L / w i :=
    Nat.div_pos (Nat.le_of_dvd hL (hw i)) (Nat.pos_of_dvd_of_pos (hw i) hL)
  refine Equiv.trans ?_ (Equiv.subtypeProdEquivSigmaSubtype
    (fun (t : (i : ι) → Fin (L / w i)) (u : ι → ℕ) =>
      base + (∑ i, w i * (t i).val) + L * (∑ i, u i) = n))
  refine (splitCoords (fun i => L / w i) hd).subtypeEquiv (fun f => ?_)
  change base + (∑ i, w i * f i) = n ↔
    base + (∑ i, w i * (f i % (L / w i))) + L * (∑ i, f i / (L / w i)) = n
  rw [Nat.add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  have step (i : ι) : w i * (f i % (L / w i)) + L * (f i / (L / w i)) = w i * f i := by
    calc
      _ = w i * (f i % (L / w i) + (L / w i) * (f i / (L / w i))) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' (hw i)]
      _ = _ := by rw [Nat.mod_add_div]
  simp only [step]

theorem card_scaled_sum (ι : Type) [Fintype ι] {L : ℕ} (hL : 0 < L) (b n : ℕ) :
    Nat.card {u : ι → ℕ // b + L * (∑ i, u i) = n} =
      if b ≤ n ∧ L ∣ (n - b) then
        Nat.card {u : ι → ℕ // ∑ i, u i = (n - b) / L}
      else 0 := by
  split
  · next h =>
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight (fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
      · rw [← hu, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hL]
      · rw [hu, Nat.mul_div_cancel' h.2, Nat.add_sub_of_le h.1]
  · next h =>
      have : IsEmpty {u : ι → ℕ // b + L * (∑ i, u i) = n} := by
        refine ⟨fun u => h ?_⟩
        rw [← u.property, Nat.add_sub_cancel_left]
        exact ⟨Nat.le_add_right _ _, dvd_mul_right _ _⟩
      exact Nat.card_of_isEmpty

end FoldGap
