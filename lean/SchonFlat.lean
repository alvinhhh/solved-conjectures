import SchonDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

noncomputable section

namespace RankKernel.Schon

variable {F J : Type} [Field F]

private def flatEquiv (σ : Equiv.Perm (Index F J)) :
    Block F J ≃ₗ[F] (Index F J → F) where
  toFun w k := flat w (σ.symm k)
  invFun f := ((fun i => f (σ (.inl (.inl i))), fun j => f (σ (.inl (.inr j)))),
    f (σ (.inr ())))
  left_inv w := by simp [flat]
  right_inv f := by
    funext k
    obtain ⟨i, rfl⟩ := σ.surjective k
    simp only [Equiv.symm_apply_apply]
    rcases i with ((i | j) | ⟨⟩) <;> rfl
  map_add' w z := by
    funext k
    rw [Pi.add_apply]
    generalize σ.symm k = i
    rcases i with ((i | j) | ⟨⟩) <;> rfl
  map_smul' a w := by
    funext k
    rw [Pi.smul_apply]
    generalize σ.symm k = i
    rcases i with ((i | j) | ⟨⟩) <;> rfl

private theorem rank_image (C : Set (Block F J)) (h0 : 0 ∈ C)
    (f : Block F J → Index F J → F) (q : Block F J → Block F J)
    (e : Block F J ≃ₗ[F] (Index F J → F)) (he : ∀ w, f w - f 0 = e (q w)) :
    Module.finrank F (affineSpan F (f '' C)).direction =
      Module.finrank F (Submodule.span F (q '' C)) := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right F (Set.mem_image_of_mem f h0),
    Set.image_image, ← e.finrank_map_eq (Submodule.span F (q '' C)), Submodule.map_span,
    Set.image_image]
  have eq : (fun x => f x -ᵥ f 0) = (fun x => e (q x)) := funext he
  rw [eq]
  rfl

theorem flat_rank [Fintype F] [Fintype J] (C : Set (Block F J)) (h0 : 0 ∈ C)
    (h : ∀ (u : J × Fˣ → Equiv.Perm F) (v : J → Equiv.Perm F) (g : Equiv.Perm F),
      (∀ i, u i 0 = 0) → (∀ j, v j 0 = 0) → g 0 = 0 →
      Module.finrank F (Submodule.span F C) ≤
        Module.finrank F (Submodule.span F (change u v g '' C)))
    (σ : Equiv.Perm (Index F J)) (π : Index F J → Equiv.Perm F) :
    Module.finrank F (affineSpan F (flat '' C)).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' (flat '' C))).direction := by
  let p (k : Index F J) := (π k).trans (Equiv.subRight (π k 0))
  have hp (k : Index F J) : p k 0 = 0 := sub_self _
  let u := fun i => p (.inl (.inl i))
  let v := fun j => p (.inl (.inr j))
  let g := p (.inr ())
  have hf (w : Block F J) : flat w - flat 0 = flatEquiv (Equiv.refl _) (id w) := by
    have hz : flat (0 : Block F J) = 0 := by
      funext i
      rcases i with ((i | j) | ⟨⟩) <;> rfl
    rw [hz, sub_zero]
    rfl
  have hr (w : Block F J) :
      relabel σ π (flat w) - relabel σ π (flat 0) = flatEquiv σ (change u v g w) := by
    funext k
    change π (σ.symm k) (flat w (σ.symm k)) - π (σ.symm k) (flat 0 (σ.symm k)) =
      flat (change u v g w) (σ.symm k)
    generalize σ.symm k = i
    rcases i with ((i | j) | ⟨⟩) <;> rfl
  rw [rank_image C h0 flat id _ hf, Set.image_id, Set.image_image,
    rank_image C h0 _ (change u v g) (flatEquiv σ) hr]
  exact h u v g (fun _ => hp _) (fun _ => hp _) (hp _)

end RankKernel.Schon
