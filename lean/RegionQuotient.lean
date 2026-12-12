import RegionDefs

noncomputable section
open Classical Finset SketchLimit
namespace SketchRegion

section
variable {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]
  {c : V} (hc : c ≠ 0) (π : V →ₗ[Bit] W)
  (hp : ∀ x y : V, π x = π y ↔ x = y ∨ x = y + c)
include hc hp

theorem out_pair {n : ℕ} (A : Cube n →ₗ[Bit] V) (p : ℝ) (y : V) :
    out p (π.comp A) (π y) = out p A y + out p A (y + c) := by
  unfold out
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hne : y ≠ y + c := by simpa [eq_comm] using hc
  by_cases h : A x = y
  · simp [LinearMap.comp_apply, h, hne]
  · simp [LinearMap.comp_apply, hp, h]

variable [Fintype V] [Fintype W]

private theorem sum_over_pairs (ho : Function.Surjective π) {M : Type} [AddCommMonoid M]
    (u : V → M) (v : W → M) (h : ∀ y, u y + u (y + c) = v (π y)) :
    ∑ y, u y = ∑ z, v z := by
  rw [← Finset.sum_fiberwise univ π u]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨y, rfl⟩ := ho z
  have hne : y ≠ y + c := by simpa [eq_comm] using hc
  have fiber : (univ.filter fun x => π x = π y) = {y, y + c} := by
    ext x
    simp [hp]
  rw [fiber, sum_pair hne, h]

theorem sum_pair (ho : Function.Surjective π) (f : W → ℝ) (g : V → ℝ) (r : ℝ)
    (hg : ∀ y, g y + g (y + c) = r) :
    ∑ y, f (π y) * g y = (∑ z, f z) * r := by
  rw [Finset.sum_mul]
  apply sum_over_pairs hc π hp ho
  intro y
  rw [(hp (y + c) y).mpr (Or.inr rfl), ← mul_add, hg]

end

theorem pair_quotient {V : Type} [Fintype V] [AddCommGroup V] [Module Bit V] {k : ℕ}
    (c : V) (hc : c ≠ 0) (hv : Fintype.card V ≤ 2 ^ (k + 1)) :
    ∃ (W : Type) (_ : Fintype W) (_ : AddCommGroup W) (_ : Module Bit W) (π : V →ₗ[Bit] W),
      Fintype.card W ≤ 2 ^ k ∧ Function.Surjective π ∧
      ∀ x y : V, π x = π y ↔ x = y ∨ x = y + c := by
  let S := Submodule.span Bit ({c} : Set V)
  let : Fintype (V ⧸ S) := Fintype.ofSurjective S.mkQ S.mkQ_surjective
  have hp : ∀ x y : V, S.mkQ x = S.mkQ y ↔ x = y ∨ x = y + c := by
    intro x y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change x - y ∈ Submodule.span Bit ({c} : Set V) ↔ _
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
      rcases bits a with rfl | rfl
      · left
        exact sub_eq_zero.mp (by simpa using ha.symm)
      · right
        rw [add_comm, ← sub_eq_iff_eq_add]
        simpa using ha.symm
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  refine ⟨V ⧸ S, inferInstance, inferInstance, inferInstance, S.mkQ, ?_, S.mkQ_surjective, hp⟩
  have hc' := sum_over_pairs hc S.mkQ hp S.mkQ_surjective (fun _ => 1 : V → ℕ)
    (fun _ => 2) (fun _ => rfl)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hc'
  rw [hc', pow_succ] at hv
  omega

end SketchRegion
