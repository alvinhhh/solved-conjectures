import WindowSpace
import WindowClass

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FiveWindow
open Finset

/-- Count vector with the five prescribed coordinates and zero elsewhere. -/
def tuple (a b c d e : ℕ) (z : ℤ) : ℝ :=
  a * (if (-2:ℤ) = z then 1 else 0) + b * (if (-1:ℤ) = z then 1 else 0) +
  c * (if 0 = z then 1 else 0) + d * (if 1 = z then 1 else 0) +
  e * (if 2 = z then 1 else 0)

/-- Finite generators given by size, balance and a single residue condition. -/
def generators (m : ℕ) : Set (ℤ → ℝ) :=
  {x | ∃ a b c d e, Admissible m a b c d e ∧ tuple a b c d e = x}

variable {m a b c d e : ℕ}

private lemma tuple_perm (h : Hits m a b c d e) :
    tuple a b c d e ∈ Set.range (@displacement m) ∩ {x | Band x} := by
  obtain ⟨p,hp⟩ := h
  constructor
  · exact ⟨p, funext fun z => hp (fun w => if w = z then 1 else 0)⟩
  · intro z hz
    simp [tuple, show (-2:ℤ) ≠ z by omega, show (-1:ℤ) ≠ z by omega,
      show 0 ≠ z by omega, show 1 ≠ z by omega, show 2 ≠ z by omega]

private def offset (p : Equiv.Perm (Fin m)) (i : Fin m) : ℤ := ((p i).val:ℤ) - i.val

private def freq (p : Equiv.Perm (Fin m)) (z : ℤ) : ℕ :=
  (univ.filter fun i => offset p i = z).card

private lemma freq_eq (p : Equiv.Perm (Fin m)) (z : ℤ) :
    (freq p z : ℝ) = displacement p z := by
  unfold freq displacement offset
  rw [← sum_filter]
  simp

private lemma band_offsets {p : Equiv.Perm (Fin m)} (h : Band (displacement p))
    (i : Fin m) : -2 ≤ offset p i ∧ offset p i ≤ 2 := by
  by_contra hn
  have hz := h (offset p i) (by omega)
  rw [← freq_eq] at hz
  have hnz : freq p (offset p i) ≠ 0 :=
    card_ne_zero.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact hnz (by exact_mod_cast hz)

private lemma decompose {p : Equiv.Perm (Fin m)} (h : Band (displacement p)) :
    Hits m (freq p (-2)) (freq p (-1)) (freq p 0) (freq p 1) (freq p 2) := by
  refine ⟨p, fun f => ?_⟩
  simp only [freq_eq, displacement, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hl, hu⟩ := band_offsets h i
  unfold offset at hl hu
  generalize ((p i).val:ℤ) - i.val = z at hl hu ⊢
  interval_cases z <;> norm_num

private theorem permutation_generators (m : ℕ) :
    Set.range (@displacement m) ∩ {x | Band x} = generators m := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨p,rfl⟩,h⟩
    refine ⟨_,_,_,_,_, necessary (decompose h), ?_⟩
    funext z
    by_cases hz : z < -2 ∨ 2 < z
    · exact ((tuple_perm (decompose h)).2 z hz).trans (h z hz).symm
    · have hlo : -2 ≤ z := by omega
      have hhi : z ≤ 2 := by omega
      interval_cases z <;> norm_num [tuple, freq_eq]
  · rintro _ ⟨_,_,_,_,_,h,rfl⟩
    exact tuple_perm (realize h)

/-- The five-point slice of all doubly stochastic anti-diagonal X-rays. -/
theorem centered_five (m : ℕ) :
    region m ∩ {x | Band x} = convexHull ℝ (generators m) := by
  rw [face, permutation_generators]


end FiveWindow

#print axioms FiveWindow.tuple
#print axioms FiveWindow.generators
#print axioms FiveWindow.centered_five
