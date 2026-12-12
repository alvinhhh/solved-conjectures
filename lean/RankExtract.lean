import RankCore
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

noncomputable section
open Classical

namespace RankKernel

variable {J F : Type*} [Field F] [Fintype J]

private lemma perm_single_sum (σ : Equiv.Perm J) (w : J → F) :
    (∑ j, Pi.single (σ j) (w (σ j))) = w := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp
  · intro j hj
    exact Pi.single_eq_of_ne (show k ≠ σ j by rintro rfl; simp at hj) _

private lemma relabel_difference (σ : Equiv.Perm J) (π : J → Equiv.Perm F)
    (w : J → F) :
    relabel σ π w - relabel σ π 0 =
      ∑ j, Pi.single (σ j) (π j (w j) - π j 0) := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp [relabel]
  · intro j hj
    exact Pi.single_eq_of_ne (show k ≠ σ j by rintro rfl; simp at hj) _

private def normalizedPerm (p : Equiv.Perm F) (a : F) (ha : a ≠ 0) :
    Equiv.Perm F where
  toFun x := a * (p x - p 0)
  invFun y := p.symm (a⁻¹ * y + p 0)
  left_inv x := by simp [ha]
  right_inv y := by simp [ha]

theorem extract {C : Set (J → F)} (h0 : 0 ∈ C) (σ : Equiv.Perm J)
    (π : J → Equiv.Perm F) (hr : affineSpan F (relabel σ π '' C) ≠ ⊤) :
    ∃ (s : Finset J) (f : J → Equiv.Perm F),
      s.Nonempty ∧ (∀ i, f i 0 = 0) ∧ ∀ c ∈ C, check s f c = 0 := by
  let L := affineSpan F (relabel σ π '' C)
  have hL (c : J → F) (hc : c ∈ C) : relabel σ π c ∈ L :=
    subset_affineSpan F _ ⟨c, hc, rfl⟩
  have hbase := hL 0 h0
  have hproper : L.direction ≠ ⊤ := by
    intro h
    exact hr ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (s := L) ⟨_, hbase⟩).mp h)
  obtain ⟨φ, hφ, hker⟩ := L.direction.exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hproper)
  let a : J → F := fun i => φ (Pi.single (σ i) 1)
  have hsingle (i : J) (x : F) : φ (Pi.single (σ i) x) = a i * x := by
    have he : Pi.single (σ i) x = x • Pi.single (σ i) (1 : F) := by
      simp [← Pi.single_smul]
    rw [he, map_smul]
    exact mul_comm x (a i)
  have hnonzero : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hφ
    apply LinearMap.ext
    intro w
    change φ w = 0
    rw [← perm_single_sum σ w, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hsingle, h j, zero_mul]
  let s : Finset J := Finset.univ.filter fun i => a i ≠ 0
  let f : J → Equiv.Perm F := fun i =>
    if hi : a i ≠ 0 then normalizedPerm (π i) (a i) hi else Equiv.refl F
  refine ⟨s, f, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, by simp [s, hi]⟩
  · intro i
    dsimp only [f]
    by_cases hi : a i ≠ 0
    · rw [dite_eq_left hi]
      change a i * (π i 0 - π i 0) = 0
      simp
    · rw [dite_eq_right hi]
      rfl
  · intro c hc
    have hvan : φ (relabel σ π c - relabel σ π 0) = 0 :=
      hker (AffineSubspace.vsub_mem_direction (hL c hc) hbase)
    rw [relabel_difference, map_sum] at hvan
    simp_rw [hsingle] at hvan
    change ∑ i ∈ s, f i (c i) = 0
    calc
      ∑ i ∈ s, f i (c i) = ∑ i ∈ s, a i * (π i (c i) - π i 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [f, hai, normalizedPerm]
      _ = ∑ i, a i * (π i (c i) - π i 0) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hai : a i = 0 := by simpa [s] using hi
        simp [hai]
      _ = 0 := hvan

end RankKernel
