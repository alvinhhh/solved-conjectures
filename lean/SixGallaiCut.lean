import SixGallaiBounds
import SixGallaiEquality

/-! Reduction of the entire two-block case to the replacement consequence
and the one-sided cover estimate. The induction ranges over all finite
vertex sets, including colourings built by replacement. -/
namespace SixGallai
open Finset

/-- Unrestricted induction hypotheses for palettes of size two through `n`. -/
def UpTo.{a,b} (C : Type b) (n : ℕ) : Prop :=
  ∀ {V : Type a} [DecidableEq V] {col : V → V → C} {U : Finset V} {K : Finset C},
    Symm col → Gallai col U → Splits col U → Admissible col U → Palette col U K →
    2 ≤ K.card → K.card ≤ n → U.card ≤ Q K.card

/-- The replacement consequence (7), restricted to sides with an internal joining edge. -/
def Replacement.{a,b} (C : Type b) [DecidableEq C] : Prop :=
  ∀ {V : Type a} [DecidableEq V] {col : V → V → C} {A : Finset V} {K : Finset C} {r : C},
    2 ≤ K.card → UpTo.{a,b} C K.card → r ∉ K →
    Symm col → Gallai col A → Splits col A → Admissible col A → Palette col A (insert r K) →
    Edge col A r →
    (∀ c ∈ K, ∀ T ⊆ A, Palette col T {r,c} → T.card ≤ 3) →
    A.card ≤ Q K.card + 1 ∧ (A.card = Q K.card + 1 → OneCover col A r)

/-- The two consequences of (8) used in the induction. In either case a cover
costs at most the half-palette allowance. In the smaller-cost case the sum is
bounded by Q+1, and in the other case the whole first side is bounded by Q+1. -/
def SideCost.{a,b} (C : Type b) [DecidableEq C] : Prop :=
  ∀ {V : Type a} [DecidableEq V] {col : V → V → C} {U A Z : Finset V}
    {K : Finset C} {r : C},
    2 ≤ K.card → UpTo.{a,b} C K.card → r ∉ K →
    Symm col → Gallai col U → Splits col U → Admissible col U → Palette col U (insert r K) →
    Cut col U A Z r → ¬ Edge col Z r →
    ∃ D ⊆ A, ¬ Edge col (A \ D) r ∧
      D.card + Z.card ≤ Q K.card + B (K.card / 2) ∧
      (D.card + Z.card ≤ Q K.card + 1 ∨ A.card ≤ Q K.card + 1)

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
  {col : V → V → C} {U A Z : Finset V} {K S : Finset C} {r : C}

omit [DecidableEq V] in
theorem Palette.drop (pal : Palette col A K) (absent : ¬ Edge col A r) :
    Palette col A (K.erase r) := by
  intro x hx y hy xy
  exact mem_erase.mpr ⟨fun e => absent ⟨x,hx,y,hy,xy,e⟩, pal x hx y hy xy⟩

/-- A joining edge on the far side leaves room for only three vertices here. -/
theorem Cut.pair_limit (cut : Cut col U A Z r) (sym : Symm col)
    (adm : Admissible col U) (e : Edge col Z r) (c : C)
    (T : Finset V) (sub : T ⊆ A) (p : Palette col T {r,c}) : T.card ≤ 3 := by
  obtain ⟨x, hx, y, hy, xy, h⟩ := e
  have pair : ({x,y} : Finset V) ⊆ Z := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have used : col x y ∈ ({r,c} : Finset C) := mem_insert.mpr (Or.inl h)
  have size := cut.sum_le sym adm sub pair (mem_insert_self r {c}) card_le_two p
    (palette_pair sym used)
  rw [card_pair xy] at size
  omega

theorem Cut.one_sided (cost : SideCost.{u,v} C) (cut : Cut col U A Z r)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (adm : Admissible col U) (pal : Palette col U K)
    (hk : 3 ≤ K.card) (ih : UpTo.{u,v} C (K.card - 1)) (absent : ¬ Edge col Z r) :
    U.card ≤ 2 * Q (K.card - 1) + 1 := by
  have hr := cut.used pal
  have n := card_erase_of_mem hr
  have minK : 2 ≤ (K.erase r).card := by omega
  have subIH : UpTo.{u,v} C (K.erase r).card := n.symm ▸ ih
  have p : Palette col U (insert r (K.erase r)) := by rwa [insert_erase hr]
  obtain ⟨D, sub, clean, _, cases⟩ :=
    cost minK subIH (notMem_erase _ _) sym g sp adm p cut absent
  have boundFree : ∀ W ⊆ U, ¬ Edge col W r → W.card ≤ Q (K.erase r).card :=
    fun W h missing => ih sym (g.restrict h) (sp.restrict h) (adm.restrict h)
      ((pal.restrict h).drop missing) minK n.le
  rw [cut.order, ← n]
  rcases cases with h | h
  · have h' := boundFree (A \ D) (Subset.trans sdiff_subset cut.left) clean
    rw [card_sdiff_of_subset sub] at h'
    omega
  · have := boundFree Z cut.right absent
    omega

theorem Cut.replaced (rep : Replacement.{u,v} C) (cut : Cut col U A Z r)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (adm : Admissible col U) (pal : Palette col U K)
    (hk : 3 ≤ K.card) (ih : UpTo.{u,v} C (K.card - 1))
    (ea : Edge col A r) (ez : Edge col Z r) :
    A.card ≤ Q (K.card - 1) + 1 ∧ (A.card = Q (K.card - 1) + 1 → OneCover col A r) := by
  have hr := cut.used pal
  have n := card_erase_of_mem hr
  have minK : 2 ≤ (K.erase r).card := by omega
  have subIH : UpTo.{u,v} C (K.erase r).card := n.symm ▸ ih
  have p : Palette col A (insert r (K.erase r)) := by
    rw [insert_erase hr]
    exact pal.restrict cut.left
  rw [← n]
  exact rep minK subIH (notMem_erase _ _) sym (g.restrict cut.left) (sp.restrict cut.left)
    (adm.restrict cut.left) p ea (fun c _ => cut.pair_limit sym adm ez c)

/-- All cut cases, with the full allowed triangle-colour set retained. -/
theorem Cut.sharp (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (cut : Cut col U A Z r) (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (adm : Admissible col U) (pal : Palette col U K)
    (hk : 3 ≤ K.card) (ih : UpTo.{u,v} C (K.card - 1))
    (allow : Allowed col U S) (pos : 1 ≤ S.card) :
    U.card ≤ bound K.card S.card := by
  have small : 2 * Q (K.card - 1) + 1 ≤ bound K.card S.card := by
    by_cases even : K.card % 2 = 0
    · have := even_cut (t := K.card) (by omega) even
      exact (show 2 * Q (K.card - 1) + 1 ≤ B K.card by omega).trans (B_le_bound _ _)
    · rw [odd_cut even]
      exact one_extra hk even pos
  by_cases ea : Edge col A r
  · by_cases ez : Edge col Z r
    · obtain ⟨leA, covA⟩ := cut.replaced rep sym g sp adm pal hk ih ea ez
      obtain ⟨leZ, covZ⟩ := (cut.reverse sym).replaced rep sym g sp adm pal hk ih ez ea
      have order := cut.order
      by_cases easy : U.card ≤ 2 * Q (K.card - 1) + 1
      · exact easy.trans small
      have eqA : A.card = Q (K.card - 1) + 1 := by omega
      have eqZ : Z.card = Q (K.card - 1) + 1 := by omega
      by_cases even : K.card % 2 = 0
      · have := even_cut (t := K.card) (by omega) even
        exact (show U.card ≤ B K.card by omega).trans (B_le_bound _ _)
      have q : Q (K.card - 1) = B (K.erase r).card := by
        rw [card_erase_of_mem (cut.used pal), Q_formula]
        split <;> omega
      have two := cut.two_colours_needed sym g sp adm pal (by omega) allow ea ez
        (covA eqA) (covZ eqZ) (by rw [← q]; exact eqA) (by rw [← q]; exact eqZ)
      by_cases t3 : K.card = 3
      · have q2 : Q (K.card - 1) = 5 := by rw [t3]; decide
        exact False.elim (cut.no_twelve sym g adm pal t3 ea ez (by omega) (by omega))
      have := odd_cut even
      exact (show U.card ≤ B K.card + 2 by omega).trans (two_extra (by omega) even two)
    · exact (cut.one_sided cost sym g sp adm pal hk ih ez).trans small
  · exact ((cut.reverse sym).one_sided cost sym g sp adm pal hk ih ea).trans small

end SixGallai

#print axioms SixGallai.UpTo
#print axioms SixGallai.Replacement
#print axioms SixGallai.SideCost
#print axioms SixGallai.Palette.drop
#print axioms SixGallai.Cut.pair_limit
#print axioms SixGallai.Cut.one_sided
#print axioms SixGallai.Cut.replaced
#print axioms SixGallai.Cut.sharp
