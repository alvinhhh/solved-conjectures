import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FiveWindow
open Finset

/-- Centered antidiagonal sums. The coordinate z corresponds to i+j = m-1+z. -/
def xray (m : ℕ) : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (ℤ → ℝ) where
  toFun M z := ∑ i, ∑ j, M i j * if (i.val:ℤ) + j.val + 1 - m = z then 1 else 0
  map_add' M N := by
    funext z
    simp only [Matrix.add_apply, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r M := by
    funext z
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- The set of count vectors, without a restriction on the window. -/
def region (m : ℕ) : Set (ℤ → ℝ) :=
  xray m '' (doublyStochastic ℝ (Fin m) : Set (Matrix (Fin m) (Fin m) ℝ))

def Band (x : ℤ → ℝ) : Prop := ∀ z, z < -2 ∨ 2 < z → x z = 0

def displacement {m : ℕ} (p : Equiv.Perm (Fin m)) (z : ℤ) : ℝ :=
  ∑ i, if ((p i).val:ℤ) - i.val = z then 1 else 0

variable {m : ℕ}

private lemma reflect (p : Equiv.Perm (Fin m)) :
    xray m (p.permMatrix ℝ) = displacement (Fin.revPerm.trans p) := by
  funext z
  change (∑ i, ∑ j, p.permMatrix ℝ i j *
    if (i.val:ℤ) + j.val + 1 - m = z then 1 else 0) = _
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin m =>
    ∑ j, p.permMatrix ℝ i j * if (i.val:ℤ) + j.val + 1 - m = z then 1 else 0)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (p (Fin.revPerm i))]
  · have h : ((Fin.revPerm i).val:ℤ) + (p (Fin.revPerm i)).val + 1 - m =
        ((p (Fin.revPerm i)).val:ℤ) - i.val := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [h]
    simp [Equiv.toPEquiv_apply]
  · intro j _ hj
    change j ≠ p i.rev at hj
    simp [Equiv.toPEquiv_apply, Ne.symm hj]
  · simp

theorem perm_hull (m : ℕ) :
    region m = convexHull ℝ (Set.range (@displacement m)) := by
  unfold region
  rw [doublyStochastic_eq_convexHull_permMatrix, LinearMap.image_convexHull]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p,rfl⟩, rfl⟩
    exact ⟨_, (reflect p).symm⟩
  · rintro _ ⟨p,rfl⟩
    let q : Equiv.Perm (Fin m) := (Fin.revPerm : Equiv.Perm (Fin m)).symm.trans p
    refine ⟨q.permMatrix ℝ, ⟨q,rfl⟩, ?_⟩
    rw [reflect]
    congr 1
    ext i
    simp [q]

private lemma band_convex : Convex ℝ {x | Band x} := by
  intro x hx y hy a b _ _ _ z hz
  change a * x z + b * y z = 0
  rw [show x z = 0 from hx z hz, show y z = 0 from hy z hz]
  simp

private lemma band_face {U : Set (ℤ → ℝ)} (hu : Convex ℝ U) :
    Convex ℝ {x : ℤ → ℝ | (∀ z, 0 ≤ x z) ∧ (Band x → x ∈ U)} := by
  rintro x ⟨hx,fx⟩ y ⟨hy,fy⟩ a b ha hb hab
  constructor
  · exact fun z => add_nonneg (mul_nonneg ha (hx z)) (mul_nonneg hb (hy z))
  intro h
  rcases ha.eq_or_lt with ha|ha
  · subst a
    rw [zero_add] at hab
    subst b
    simpa using fy (by simpa using h)
  rcases hb.eq_or_lt with hb|hb
  · subst b
    rw [add_zero] at hab
    subst a
    simpa using fx (by simpa using h)
  refine hu (fx ?_) (fy ?_) ha.le hb.le hab
  · intro z hz
    have ht : a*x z + b*y z = 0 := h z hz
    by_contra hn
    exact (add_pos_of_pos_of_nonneg (mul_pos ha ((hx z).lt_of_ne (Ne.symm hn)))
      (mul_nonneg hb.le (hy z))).ne' ht
  · intro z hz
    have ht : a*x z + b*y z = 0 := h z hz
    by_contra hn
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hx z))
      (mul_pos hb ((hy z).lt_of_ne (Ne.symm hn)))).ne' ht

/-- Restricting the X-ray to the five-point window cuts out a face. -/
theorem face (m : ℕ) :
    region m ∩ {x | Band x} =
    convexHull ℝ (Set.range (@displacement m) ∩ {x | Band x}) := by
  rw [perm_hull]
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hb⟩
    let S := Set.range (@displacement m) ∩ {x | Band x}
    have hin : Set.range (@displacement m) ⊆
        {v : ℤ → ℝ | (∀ z, 0 ≤ v z) ∧ (Band v → v ∈ convexHull ℝ S)} := by
      rintro _ ⟨p,rfl⟩
      constructor
      · intro z
        apply sum_nonneg
        intro i _
        split <;> norm_num
      · intro h
        exact subset_convexHull ℝ S ⟨⟨p,rfl⟩, h⟩
    exact (convexHull_min hin (band_face (convex_convexHull ℝ S)) hx).2 hb
  · exact convexHull_min (fun _ hx => ⟨subset_convexHull ℝ _ hx.1, hx.2⟩)
      ((convex_convexHull ℝ _).inter band_convex)


end FiveWindow

#print axioms FiveWindow.xray
#print axioms FiveWindow.region
#print axioms FiveWindow.Band
#print axioms FiveWindow.displacement
#print axioms FiveWindow.perm_hull
#print axioms FiveWindow.face
