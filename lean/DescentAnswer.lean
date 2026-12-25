import DescentRay

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

namespace XRayDescent
open Relation

/-- A four-edge directed walk through one common site suffices. -/
private theorem hub {n : ℕ} {u : ℕ → ℕ} (p : Equiv.Perm (Fin n))
    (o : Fin n) (before after : Fin n → Fin n)
    (h : ∀ i, Tight n u i (p i) ∧
      Tight n u i (p (before i)) ∧ Tight n u (before i) (p o) ∧
      Tight n u o (p (after i)) ∧ Tight n u (after i) (p i)) :
    TotalSupport n u := by
  refine support_of_paths p (fun i => (h i).1) ?_
  intro i j
  obtain ⟨_,h₁,h₂,_,_⟩ := h i
  obtain ⟨_,_,_,h₃,h₄⟩ := h j
  exact ((((ReflTransGen.refl (r := fun a b => Tight n u a (p b)) (a := i)).tail
    h₁).tail h₂).tail h₃).tail h₄

private def pivot (i : Fin 21) : Fin 21 :=
  ⟨if i.val = 0 then 0 else if i.val ≤ 4 then 5-i.val else 25-i.val, by split_ifs <;> omega⟩

private def matching : Equiv.Perm (Fin 21) :=
  ⟨pivot, pivot, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

theorem fine_total : TotalSupport 21 fine := by
  apply hub matching 0
    (fun i => if i.val = 7 ∨ i.val = 8 then 1 else 0)
    (fun i => if i.val = 17 ∨ i.val = 18 then 4 else 0)
  simp only [table_iff fine_min]
  decide +kernel

private def original (i : Fin 11) : Fin 11 :=
  ⟨if i.val = 0 then 0 else if i.val ≤ 2 then 3-i.val else 13-i.val, by split_ifs <;> omega⟩

private def originalMatching : Equiv.Perm (Fin 11) :=
  ⟨original, original, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

theorem coarse_total : TotalSupport 11 coarse := by
  apply hub originalMatching 0
    (fun i => if i.val = 4 then 1 else 0)
    (fun i => if i.val = 9 then 2 else 0)
  simp only [table_iff coarse_min]
  decide +kernel

/-- Spreading need not preserve the ray property in the reverse direction,
even when both tight graphs have total support. -/
theorem counterexample :
    Normalized 11 coarse ∧ TotalSupport 11 coarse ∧ ¬ Ray 11 coarse ∧
    Normalized (2*(11-1)+1) (spread 2 coarse) ∧
    TotalSupport (2*(11-1)+1) (spread 2 coarse) ∧ Ray (2*(11-1)+1) (spread 2 coarse) :=
  ⟨normalized_coarse, coarse_total, coarse_not_ray, normalized_fine, fine_total, fine_ray⟩


end XRayDescent

#print axioms XRayDescent.fine_total
#print axioms XRayDescent.coarse_total
#print axioms XRayDescent.counterexample
