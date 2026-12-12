import SchonGraph
import SchonForcing
import SchonFlat
import SwitchStable

noncomputable section
open Classical
namespace RankKernel.Schon

variable {F J : Type} [Field F] [Fintype F] [Fintype J]

/-- No coordinate or alphabet permutation lowers the affine rank. -/
def MinimalRank (B : Set (J → F)) : Prop :=
  ∀ (σ : Equiv.Perm J) (π : J → Equiv.Perm F),
    Module.finrank F (affineSpan F B).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' B)).direction

omit [Fintype F] [Fintype J] in
private theorem dir_span (B : Set (J → F)) (hz : 0 ∈ B) :
    (affineSpan F B).direction = Submodule.span F B := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right F hz]
  simp

private def totalMap : Free F J →ₗ[F] (J → F) where
  toFun := total
  map_add' := by intros; ext; simp [total, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [total, Finset.mul_sum]

/-- Rank minimality passes to the next stage for an arbitrary function fixing zero. -/
theorem preserves [Nontrivial J] (B : Set (J → F)) (f : (J → F) → F)
    (hz : 0 ∈ B) (hf : f 0 = 0) (hr : MinimalRank B) :
    MinimalRank (construction B f) := by
  have h0 : 0 ∈ ensemble B f := by
    refine ⟨0, 0, hz, ?_⟩
    exact Prod.ext (Prod.ext rfl (by ext j; simp [word, total])) (by simp [word, parity, hf])
  apply flat_rank _ h0
  intro u v g hu hv hg
  let D := change u v g '' ensemble B f
  let t : (J → F) → (J → F) := fun b j => v j (b j)
  have htz : t 0 = 0 := funext hv
  have hb := hr (Equiv.refl J) v
  change Module.finrank F (affineSpan F B).direction ≤
    Module.finrank F (affineSpan F (t '' B)).direction at hb
  rw [dir_span _ hz, dir_span _ (show 0 ∈ t '' B from ⟨0, hz, htz⟩)] at hb
  refine graph_compare (ensemble B f) D B (t '' B) totalMap hb ?_ ?_ ?_
    (force_graph B f hz hf u v g hu hv hg)
  · rintro _ ⟨x, b, hm, rfl⟩
    change b + total x - total x ∈ B
    rwa [add_sub_cancel_right]
  · rintro _ ⟨b, hm, rfl⟩
    refine ⟨g (f b), word 0 b (f b), ⟨0, b, hm, rfl⟩, ?_⟩
    simp [change, word, total, parity, t, hu, funext_iff]
  · intro x
    let y : Free F J := fun i => (u i).symm (x i)
    let w := word y 0 (f 0)
    refine ⟨(change u v g w).1.2, (change u v g w).2, w, ⟨y, 0, hz, rfl⟩, ?_⟩
    exact Prod.ext (Prod.ext (funext fun i => (u i).apply_symm_apply _) rfl) rfl

theorem linear_base [Nontrivial J] (H : Submodule F (J → F)) (f : (J → F) → F)
    (hp : Perfect (H : Set (J → F))) (hf : f 0 = 0) (hq : 2 < Fintype.card F) :
    MinimalRank (construction (H : Set (J → F)) f) := by
  apply preserves _ f H.zero_mem hf
  apply small_switch H _ hp hq (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  rw [Set.inter_self]
  exact Nat.mul_lt_mul_of_pos_right (by omega) Nat.card_pos

end RankKernel.Schon
