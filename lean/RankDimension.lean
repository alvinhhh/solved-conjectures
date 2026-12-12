import RankRigidity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Lean.Elab.Tactic.Omega

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F] {C : Set (J → F)}

/-- The linear space of directions whose every scalar multiple translates into the code. -/
def translationKernel (C : Set (J → F)) : Submodule F (J → F) where
  carrier := {h | Shift C h}
  zero_mem' := by intro c hc a; simpa using hc
  add_mem' := by
    intro h k hh hk c hc a
    simpa [smul_add, add_assoc] using hk _ (hh c hc a) a
  smul_mem' := by
    intro a h hh c hc b
    simpa [smul_smul, mul_comm] using hh c hc (a * b)

@[simp] theorem mem_translationKernel (h : J → F) :
    h ∈ translationKernel C ↔ Shift C h := Iff.rfl

/-- For a conic code the linear kernel is the ordinary translation stabilizer. -/
theorem mem_translationKernel_iff (hc : Conic C) (h : J → F) :
    h ∈ translationKernel C ↔ (fun x : J → F => x + h) '' C = C := by
  constructor
  · intro hh
    ext x
    constructor
    · rintro ⟨c, hcm, rfl⟩
      simpa using hh c hcm 1
    · intro hx
      refine ⟨x + (-1 : F) • h, hh x hx (-1), ?_⟩
      simp
  · intro hh
    apply (shift_iff hc h).mpr
    intro c hcm
    rw [← hh]
    exact ⟨c, hcm, rfl⟩

variable [Fintype F] [Fintype J]

/-- Every fixed position is zero on the translation kernel. -/
theorem kernel_zero_on_fixedPositions (i : J) (hi : i ∈ fixedPositions C)
    (h : translationKernel C) : h.val i = 0 := by
  apply (Finset.mem_filter.mp hi).2 h.val
  intro c hcm
  simpa using h.property c hcm 1

/-- Restriction to the complement of the fixed positions is injective on the kernel. -/
def kernelRestriction (C : Set (J → F)) :
    translationKernel C →ₗ[F] (↥(fixedPositions C)ᶜ → F) where
  toFun h i := h.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernelRestriction_injective :
    Function.Injective (kernelRestriction C) := by
  intro h k he
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ fixedPositions C
  · rw [kernel_zero_on_fixedPositions i hi h, kernel_zero_on_fixedPositions i hi k]
  · exact congrFun he ⟨i, Finset.mem_compl.mpr hi⟩

/-- Dimension plus the number of coordinates fixed by all translations is at most the length. -/
theorem kernel_finrank_add_fixedPositions_le :
    Module.finrank F (translationKernel C) + (fixedPositions C).card ≤ Fintype.card J := by
  have hd := LinearMap.finrank_le_finrank_of_injective (kernelRestriction_injective (C := C))
  have hs := Finset.card_le_univ (fixedPositions C)
  simp only [Module.finrank_pi, Fintype.card_coe, Finset.card_compl] at hd
  omega

/-- A translation kernel of dimension greater than `n - H` forces rank rigidity. -/
theorem kernel_dimension_rigidity (hp : Perfect C) (hc : Conic C)
    (hr : affineSpan F C = ⊤) {H : ℕ}
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H)
    (hk : Fintype.card J - H < Module.finrank F (translationKernel C))
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' C) = ⊤ := by
  apply kernel_rigidity hp hc hr hH h3
  have hd := kernel_finrank_add_fixedPositions_le (C := C)
  omega

/-- The sphere-count equation at positive redundancy implies `H ≤ n`. -/
theorem redundancy_le_length {H : ℕ}
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H) : H ≤ Fintype.card J := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : 1 ≤ Fintype.card J := by
    by_contra hn
    have hz : Fintype.card J = 0 := by omega
    have he : Fintype.card F * H = 1 := by simpa [hz] using hH
    have hm := Nat.mul_le_mul_left (Fintype.card F) (show 1 ≤ H by omega)
    simp only [Nat.mul_one] at hm
    omega
  have he : Fintype.card F * H + Fintype.card J =
      1 + Fintype.card F * Fintype.card J := by
    calc
      Fintype.card F * H + Fintype.card J =
          (1 + Fintype.card J * (Fintype.card F - 1)) + Fintype.card J := by rw [hH]
      _ = 1 + Fintype.card J * ((Fintype.card F - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ = 1 + Fintype.card F * Fintype.card J := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F), Nat.mul_comm]
  by_contra hnH
  have ht := Nat.mul_lt_mul_of_pos_left (show Fintype.card J < H by omega)
    (show 0 < Fintype.card F by omega)
  omega

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The preimage of a syndrome set under a linear map. -/
def syndromeCode (M : (J → F) →ₗ[F] W) (V : Set W) : Set (J → F) :=
  {x | M x ∈ V}

omit [Fintype F] [Fintype J] in
/-- Scalar closure is inherited by a syndrome preimage. -/
theorem syndromeCode_conic (M : (J → F) →ₗ[F] W) (V : Set W)
    (hV : ∀ v ∈ V, ∀ a : F, a • v ∈ V) : Conic (syndromeCode M V) := by
  intro c hc a
  change M (a • c) ∈ V
  rw [map_smul]
  exact hV _ hc a

omit [Fintype F] [Fintype J] in
/-- Every zero-syndrome direction belongs to the code's translation kernel. -/
theorem ker_le_translationKernel (M : (J → F) →ₗ[F] W) (V : Set W) :
    LinearMap.ker M ≤ translationKernel (syndromeCode M V) := by
  intro h hh c hc a
  change M (c + a • h) ∈ V
  rw [map_add, map_smul, LinearMap.mem_ker.mp hh, smul_zero, add_zero]
  exact hc

variable [FiniteDimensional F W]

omit [Fintype F] in
/-- The codimension of the code's translation kernel is bounded by the syndrome dimension. -/
theorem syndromeCode_kernel_codimension_le (M : (J → F) →ₗ[F] W) (V : Set W) :
    Fintype.card J ≤ Module.finrank F W +
      Module.finrank F (translationKernel (syndromeCode M V)) := by
  have hn := M.finrank_range_add_finrank_ker
  have hr := (LinearMap.range M).finrank_le
  have hk := Submodule.finrank_mono (ker_le_translationKernel M V)
  rw [Module.finrank_pi] at hn
  omega

/-- At most the target dimension many coordinates can be fixed by all code translations. -/
theorem syndromeCode_fixedPositions_card_le (M : (J → F) →ₗ[F] W) (V : Set W) :
    (fixedPositions (syndromeCode M V)).card ≤ Module.finrank F W := by
  have hn := syndromeCode_kernel_codimension_le M V
  have hk := kernel_finrank_add_fixedPositions_le (C := syndromeCode M V)
  omega

/-- Syndrome dimension below `H` implies the strict kernel-dimension hypothesis. -/
theorem syndromeCode_kernel_dimension_gt (M : (J → F) →ₗ[F] W) (V : Set W)
    {H : ℕ}
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H) (hW : Module.finrank F W < H) :
    Fintype.card J - H < Module.finrank F (translationKernel (syndromeCode M V)) := by
  have hn := redundancy_le_length hH h3
  have hk := syndromeCode_kernel_codimension_le M V
  omega

/-- A perfect full-rank scalar-closed syndrome preimage has invariant affine rank
when the target dimension is below `H`. -/
theorem syndromeCode_rigidity (M : (J → F) →ₗ[F] W) (V : Set W)
    (hV : ∀ v ∈ V, ∀ a : F, a • v ∈ V)
    (hp : Perfect (syndromeCode M V))
    (hr : affineSpan F (syndromeCode M V) = ⊤) {H : ℕ}
    (hH : Fintype.card F * H = 1 + Fintype.card J * (Fintype.card F - 1))
    (h3 : 3 ≤ H) (hW : Module.finrank F W < H)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' syndromeCode M V) = ⊤ :=
  kernel_dimension_rigidity hp (syndromeCode_conic M V hV) hr hH h3
    (syndromeCode_kernel_dimension_gt M V hH h3 hW) σ π

end RankKernel
