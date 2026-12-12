import IVIso
import IVSlices

namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α]

theorem curve_le {f g : Game α} (h : ∀ S, f S ≤ g S) (U : Finset α)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : curve U f t ≤ curve U g t :=
  sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (h S) (mass_nonneg (fun _ => t) (fun _ => ht) U S)

theorem curve_range {f : Game α} (h : Binary f) (U : Finset α)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : curve U f t ∈ Set.Icc (0:ℝ) 1 := by
  have bounds (S : Finset α) : 0 ≤ f S ∧ f S ≤ 1 := by
    rcases h S with hz | ho
    · simp [hz]
    · simp [ho]
  constructor
  · have lo := curve_le (f := fun _ => 0) (g := f) (fun S => (bounds S).1) U ht
    simpa [curve] using lo
  · have hi := curve_le (f := f) (g := fun _ => 1) (fun S => (bounds S).2) U ht
    simpa [curve, mass_sum] using hi

theorem section_mono {f : Game α} (h : Monotone f) (a : α) :
    Monotone (fun S => f (insert a S)) :=
  fun _ _ hst => h (Finset.insert_subset_insert a hst)

theorem iso_bound {f : Game α} (hm : Monotone f) (hf : Binary f) (U : Finset α) :
    tak U.card (curve U f (1/2)) ≤ influence U f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [tak, influence]
  | @insert a U ha ih =>
    let g : Game α := fun S => f (insert a S)
    have hg : Binary g := fun S => hf (insert a S)
    have half : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have hab : curve U f (1/2) ≤ curve U g (1/2) :=
      curve_le (fun S => hm (Finset.subset_insert a S)) U half
    have hs := tak_split (curve_grid U hf) (curve_grid U hg) (curve_range hf U half).1
      hab (curve_range hg U half).2
    have hc : curve (insert a U) f (1/2) = (curve U f (1/2) + curve U g (1/2))/2 := by
      rw [curve_insert ha]
      unfold g
      ring
    rw [card_insert_of_notMem ha, hc, split_influence ha]
    refine hs.trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add (ih hm hf) (ih (section_mono hm a) hg)) (by norm_num))

end Inverse

#print axioms Inverse.curve_le
#print axioms Inverse.curve_range
#print axioms Inverse.section_mono
#print axioms Inverse.iso_bound
