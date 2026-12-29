import FoldCells
import FoldSeparate
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

/-! The two copies of the free quotient vector and their common period. -/

noncomputable section
namespace FoldGap

abbrev Residue (d : ℕ) := {r : Word d // small r}
abbrev Admissible (d : ℕ) := {r : Word d // small r ∧ good r}
abbrev Slot (d : ℕ) := Fin d ⊕ Fin d

instance residueFintype (d : ℕ) : Fintype (Residue d) :=
  Fintype.ofInjective (fun r : Residue d => fun i : Fin d =>
    (⟨r.val i, r.property i⟩ : Fin (2*d)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

instance admissibleFintype (d : ℕ) : Fintype (Admissible d) :=
  Fintype.ofInjective (fun r : Admissible d => (⟨r.val, r.property.1⟩ : Residue d))
    (fun _ _ h => Subtype.ext (congrArg (fun r : Residue d => r.val) h))

def commonPeriod (d : ℕ) : ℕ := 2*d * Finset.univ.lcm (fun j : Fin d => j.val + 1)

def price (d : ℕ) : Slot d → ℕ :=
  Sum.elim (fun j => 2*d * (j.val + 1)) (fun j => 2*d * (j.val + 1))

theorem period_pos {d : ℕ} (hd : 0 < d) : 0 < commonPeriod d :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd)
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)))

theorem price_dvd (d : ℕ) (i : Slot d) : price d i ∣ commonPeriod d := by
  have step (j : Fin d) : 2*d*(j.val+1) ∣ commonPeriod d :=
    Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (f := fun t : Fin d => t.val + 1) (Finset.mem_univ j))
  cases i with
  | inl j => exact step j
  | inr j => exact step j

theorem weight_sum {d : ℕ} (u : Word d) :
    weight u = ∑ j : Fin d, (j.val+1) * u j := by
  rw [weight, total_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gapCells, dite_eq_left i.isLt]

theorem free_price {d : ℕ} (u v : Word d) :
    (∑ i : Slot d, price d i * Sum.elim u v i) = 2*d * (weight u + weight v) := by
  rw [Fintype.sum_sum_type, weight_sum, weight_sum, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [price, Sum.elim_inl, Sum.elim_inr, Nat.mul_assoc]

def baseP {d : ℕ} (p : Residue d × Residue d) : ℕ :=
  d*d + weight p.1.val + weight p.2.val +
    2*d*(weight (forced p.1.val p.2.val) + weight (forced p.2.val p.1.val))

def baseC {d : ℕ} (p : Admissible d × Admissible d) : ℕ :=
  d*d + weight p.1.val + weight p.2.val

def periodEquivP (d n : ℕ) :
    {p : Parameters d // parameterSize p = n} ≃
      {p : (Residue d × Residue d) × (Slot d → ℕ) //
        baseP p.1 + ∑ i, price d i * p.2 i = n} := by
  refine ((Equiv.refl (Residue d × Residue d)).prodCongr
    (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) ℕ).symm).subtypeEquiv ?_
  rintro ⟨⟨r,s⟩,u,v⟩
  change _ ↔ baseP (r,s) + (∑ i, price d i * Sum.elim u v i) = n
  rw [free_price]
  rfl

def periodEquivC (d n : ℕ) :
    {p : SeparateData d × SeparateData d // separateSize p.1 p.2 = n} ≃
      {p : (Admissible d × Admissible d) × (Slot d → ℕ) //
        baseC p.1 + ∑ i, price d i * p.2 i = n} := by
  let e := (Equiv.prodProdProdComm (Admissible d) (Word d) (Admissible d) (Word d)).trans
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) ℕ).symm)
  refine e.subtypeEquiv ?_
  rintro ⟨⟨r,u⟩,s,v⟩
  change _ ↔ baseC (r,s) + (∑ i, price d i * Sum.elim u v i) = n
  rw [free_price]
  rfl

end FoldGap
