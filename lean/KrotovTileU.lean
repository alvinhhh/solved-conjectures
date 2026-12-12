import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic

/-!
# The shifted planes of Krotov's Theorem 2

We index a plane by its middle coordinate, the index of the vertical shift
in arXiv:2207.00105v2. Setting the first free coordinate to zero and the
shift to one gives a family indexed by the second free coordinate (slope).
Any two different slopes span the whole product as the middle index varies.
-/

namespace KrotovTwo

variable {F : Type*} [Field F] {m : ℕ}

private def axisU (i : Fin m) : Fin m → F :=
  fun j => if j = i then 1 else 0

/-- For middle coordinate i, the horizontal plane has free coordinates
i−1 and i and fixed nonzero coordinate i+1. Here we take all nonzero shifts. -/
private def onPlaneU (x : Fin m → F) (i : Fin m) : Prop :=
  x (finRotate m i) ≠ 0 ∧
  ∀ k, k ≠ (finRotate m).symm i → k ≠ i → k ≠ finRotate m i → x k = 0

/-- The horizontal space with the indicated planes removed and their
translates by the corresponding multiples of the vertical axes inserted. -/
def tileU (F : Type*) [Field F] (m : ℕ) : Set ((Fin m → F) × (Fin m → F)) :=
  {p | (p.2 = 0 ∧ ∀ i, ¬onPlaneU p.1 i) ∨
    ∃ i, onPlaneU p.1 i ∧ p.2 = p.1 (finRotate m i) • axisU i}

theorem zero_mem_tileU : 0 ∈ tileU F m :=
  Or.inl ⟨rfl, fun _ h => h.1 rfl⟩

private theorem onPlaneU_smul {a : F} (ha : a ≠ 0) (x : Fin m → F) (i : Fin m) :
    onPlaneU (a • x) i ↔ onPlaneU x i := by
  simp only [onPlaneU, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ha, false_or]

theorem smul_mem_tileU (a : F) (x : (Fin m → F) × (Fin m → F))
    (hx : x ∈ tileU F m) : a • x ∈ tileU F m := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]
    exact zero_mem_tileU
  rcases hx with ⟨hy, hx⟩ | ⟨i, hi, hy⟩
  · exact Or.inl ⟨by simp [hy], fun i h => hx i ((onPlaneU_smul ha x.1 i).mp h)⟩
  · refine Or.inr ⟨i, (onPlaneU_smul ha x.1 i).mpr hi, ?_⟩
    simp only [Prod.smul_snd, Prod.smul_fst, hy, Pi.smul_apply, smul_eq_mul, smul_smul]

private theorem rotate_neU (hm : 5 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  cases m with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split at hv
    · subst i
      simp only [Fin.val_last] at hv
      omega
    · omega

private def rayU (i : Fin m) (t : F) : (Fin m → F) × (Fin m → F) :=
  (t • axisU i + axisU (finRotate m i), axisU i)

private theorem rayU_mem (hm : 5 ≤ m) (i : Fin m) (t : F) :
    rayU i t ∈ tileU F m := by
  have hv : (rayU i t).1 (finRotate m i) = 1 := by
    simp only [rayU, axisU, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ite_eq_right (rotate_neU hm i), ite_true, mul_zero, zero_add]
  refine Or.inr ⟨i, ⟨by rw [hv]; exact one_ne_zero, ?_⟩, by rw [hv, one_smul]; rfl⟩
  intro k _ hki hkn
  simp only [rayU, axisU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_eq_right hki, ite_eq_right hkn,
    mul_zero, add_zero]

private theorem rayU_ne_zero (i : Fin m) (t : F) : rayU i t ≠ 0 := by
  intro h
  have hy := congrFun (congrArg Prod.snd h) i
  simp [rayU, axisU] at hy

/-- Subtract slopes to recover the horizontal axes, then remove the
horizontal part of each ray to obtain the vertical axes. -/
private theorem rays_spanU (P : Submodule F ((Fin m → F) × (Fin m → F)))
    {s t : F} (hst : s ≠ t)
    (hs : ∀ i, rayU i s ∈ P) (ht : ∀ i, rayU i t ∈ P) : P = ⊤ := by
  have hx (i : Fin m) : (axisU i, 0) ∈ P := by
    apply (P.smul_mem_iff (sub_ne_zero.mpr hst)).mp
    simpa only [rayU, Prod.mk_sub_mk, add_sub_add_right_eq_sub, sub_self,
      Prod.smul_mk, sub_smul, smul_zero] using P.sub_mem (hs i) (ht i)
  have hy (i : Fin m) : (0, axisU i) ∈ P := by
    have h := P.sub_mem (hs i) (P.add_mem (P.smul_mem s (hx i)) (hx (finRotate m i)))
    simpa [rayU] using h
  rw [Submodule.eq_top_iff']
  rintro ⟨x, y⟩
  have hsum : (∑ i, (x i • (axisU i, 0) + y i • (0, axisU i)) :
      (Fin m → F) × (Fin m → F)) = (x, y) := by
    apply Prod.ext <;> funext j <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, axisU, mul_ite]
  rw [← hsum]
  exact P.sum_mem fun i _ => P.add_mem (P.smul_mem _ (hx i)) (P.smul_mem _ (hy i))

/-- On a scaled ray the two coordinate sums are proportional to t+1 and 1.
Values away from these rays are immaterial. -/
private def slopeU (x : (Fin m → F) × (Fin m → F)) : F :=
  (∑ i, x.1 i) / (∑ i, x.2 i) - 1

private theorem slopeU_of_ray {x : (Fin m → F) × (Fin m → F)}
    {i : Fin m} {t a : F} (h : rayU i t = a • x) : slopeU x = t := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at h
    exact rayU_ne_zero i t h
  calc
    slopeU x = slopeU (a • x) := by
      simp only [slopeU, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, mul_div_mul_left _ _ ha]
    _ = t := by rw [← h]; simp [slopeU, rayU, axisU, Finset.sum_add_distrib, mul_ite]

private theorem span_by_slopesU {J : Type*} (M : J → (Fin m → F) × (Fin m → F))
    (hm : 5 ≤ m) (hM : ∀ x ∈ tileU F m, x ≠ 0 → ∃ j : J, ∃ a : F, x = a • M j)
    (A : Set J) {s t : F} (hst : s ≠ t)
    (hA : ∀ j, slopeU (M j) = s ∨ slopeU (M j) = t → j ∈ A) :
    Submodule.span F (M '' A) = ⊤ := by
  have h (u : F) (hu : u = s ∨ u = t) (i : Fin m) :
      rayU i u ∈ Submodule.span F (M '' A) := by
    obtain ⟨j, a, he⟩ := hM _ (rayU_mem hm i u) (rayU_ne_zero i u)
    have hj := hA j (by rw [slopeU_of_ray he]; exact hu)
    rw [he]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨j, hj, rfl⟩)
  exact rays_spanU _ hst (h s (.inl rfl)) (h t (.inr rfl))

private theorem fourSlopesU {α : Type*} [Fintype α] (hq : 4 ≤ Fintype.card α) :
    Nonempty (Fin 4 ↪ α) :=
  Function.Embedding.nonempty_of_card_le (by simpa using hq)

variable [Fintype F]

theorem span_tileU (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m) :
    Submodule.span F (tileU F m) = ⊤ := by
  obtain ⟨f⟩ := fourSlopesU hq
  exact rays_spanU _ (f.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
    (fun i => Submodule.subset_span (rayU_mem hm i (f 0)))
    (fun i => Submodule.subset_span (rayU_mem hm i (f 1)))

/-- Take the columns of two slopes as the first block. The complement
contains two further slopes, and therefore spans independently. -/
theorem twoBlocks_tileU (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    {J : Type*} [Fintype J] (M : J → (Fin m → F) × (Fin m → F))
    (hM : ∀ x ∈ tileU F m, x ≠ 0 → ∃ j : J, ∃ a : F, x = a • M j) :
    ∃ A B : Set J, Disjoint A B ∧ Submodule.span F (M '' A) = ⊤ ∧
      Submodule.span F (M '' B) = ⊤ := by
  obtain ⟨f⟩ := fourSlopesU hq
  let A : Set J := {j | slopeU (M j) = f 0 ∨ slopeU (M j) = f 1}
  refine ⟨A, Aᶜ, disjoint_compl_right,
    span_by_slopesU M hm hM A (f.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
      (fun _ h => h),
    span_by_slopesU M hm hM Aᶜ (f.injective.ne (show (2 : Fin 4) ≠ 3 by decide)) ?_⟩
  intro j hj
  change ¬(slopeU (M j) = f 0 ∨ slopeU (M j) = f 1)
  rcases hj with h | h <;> rw [h] <;> simp only [f.injective.eq_iff] <;> decide

end KrotovTwo
