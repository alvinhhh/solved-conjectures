import RankCore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*}

/-- The symbol permutations exchanging a pair at one coordinate. -/
def pairSwap (i : J) (a b : F) : J → Equiv.Perm F :=
  fun j => if j = i then Equiv.swap a b else Equiv.refl F

private def flipAt (i : J) (a b : F) : (J → F) → (J → F) :=
  relabel (Equiv.refl J) (pairSwap i a b)

private theorem flip_twice (i : J) (a b : F) (x : J → F) :
    flipAt i a b (flipAt i a b x) = x := by
  funext j
  by_cases hj : j = i <;> simp [flipAt, relabel, pairSwap, hj]

private theorem flip_away (i : J) (a b : F) (x : J → F) {j : J} (hj : j ≠ i) :
    flipAt i a b x j = x j := by
  simp [flipAt, relabel, pairSwap, hj]

private theorem flip_here (i : J) (a b : F) (x : J → F) :
    flipAt i a b x i = Equiv.swap a b (x i) := by
  simp [flipAt, relabel, pairSwap]

private theorem flip_perfect {S : Set (J → F)} (hp : Perfect S) (i : J) (a b : F) :
    Perfect (flipAt i a b '' S) := by
  intro x
  obtain ⟨c, ⟨hc, hnear⟩, hu⟩ := hp (flipAt i a b x)
  refine ⟨flipAt i a b c, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · intro j k hj hk
    apply hnear j k
    · intro h
      apply hj
      exact (congrFun (flip_twice i a b x) j).symm.trans (congrArg (pairSwap i a b j) h)
    · intro h
      apply hk
      exact (congrFun (flip_twice i a b x) k).symm.trans (congrArg (pairSwap i a b k) h)
  · rintro _ ⟨⟨y, hy, rfl⟩, h⟩
    apply congrArg (flipAt i a b)
    refine hu y ⟨hy, ?_⟩
    intro j k hj hk
    apply h j k
    · intro he
      exact hj ((congrArg (pairSwap i a b j) he).trans (congrFun (flip_twice i a b y) j))
    · intro he
      exact hk ((congrArg (pairSwap i a b k) he).trans (congrFun (flip_twice i a b y) k))

private theorem near_unique {S : Set (J → F)} (hp : Perfect S) {x y : J → F}
    (hx : x ∈ S) (hy : y ∈ S) (i : J) (h : ∀ j, j ≠ i → x j = y j) : x = y := by
  have only : ∀ j, x j ≠ y j → j = i := fun j hj => by
    by_contra hn
    exact hj (h j hn)
  exact (hp x).unique ⟨hx, fun _ _ h' => (h' rfl).elim⟩
    ⟨hy, fun j k hj hk => (only j hj).trans (only k hk).symm⟩

private theorem has_one [Field F] [Fintype J] (H : Submodule F (J → F))
    (hp : Perfect (H : Set (J → F))) (hn : 2 ≤ Fintype.card J) (i : J) :
    ∃ x ∈ H, x i = 1 := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  let w : J → F := fun k => if k = i ∨ k = j then 1 else 0
  obtain ⟨x, ⟨hx, h⟩, _⟩ := hp w
  refine ⟨x, hx, ?_⟩
  by_contra hi
  have hi' : w i ≠ x i := by simpa [w] using Ne.symm hi
  have haway : ∀ k, k ≠ i → w k = x k := by
    intro k hk
    by_contra hd
    exact hk (h k i hd hi')
  let y : J → F := fun k => if k = j then 1 else 0
  have hy : ∀ k, k ≠ i → y k = x k := by
    intro k hk
    rw [← haway k hk]
    simp [y, w, hk]
  have hz : x = 0 := (hp y).unique
    ⟨hx, fun k l hk hl => by
      by_contra hkl
      by_cases hki : k = i
      · exact hl (hy l (by rw [← hki]; exact Ne.symm hkl))
      · exact hk (hy k hki)⟩
    ⟨H.zero_mem, fun k l hk hl => by
      simp [y] at hk hl
      exact hk.trans hl.symm⟩
  have := haway j hj
  simp [w, hz] at this

private theorem stays {i : J} {a b : F} {x : J → F} (hx : x i ∈ ({a, b} : Set F)ᶜ) :
    flipAt i a b x = x := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [flip_here]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
  · exact flip_away i a b x hj

private theorem overlap_set {S : Set (J → F)} (hp : Perfect S) (i : J) {a b : F} (hab : a ≠ b) :
    (flipAt i a b '' S) ∩ S = {x | x i ∈ ({a, b} : Set F)ᶜ ∧ x ∈ S} := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have he := near_unique hp hx hy i (fun _ hj => flip_away i a b y hj)
    rw [he]
    refine ⟨?_, hy⟩
    have h := congrFun he i
    rw [flip_here] at h
    rintro (ha | hb)
    · rw [ha, Equiv.swap_apply_left] at h
      exact hab h.symm
    · change y i = b at hb
      rw [hb, Equiv.swap_apply_right] at h
      exact hab h
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, h, stays hx⟩, h⟩

variable [Field F]

/-- Exchange a prescribed symbol with the symbol at i, translating along e. -/
private theorem uniform_count (H : Submodule F (J → F)) (i : J) (T : Set F)
    (e : J → F) (he : e ∈ H) (hi : e i = 1) :
    Nat.card F * Nat.card (↥{x : J → F | x i ∈ T ∧ x ∈ H}) = Nat.card T * Nat.card H := by
  let shift := fun (t : F) (x : J → F) => x + (t - x i) • e
  have at_i (t : F) (x : J → F) : shift t x i = t := by
    simp [shift, hi]
  have inv (t : F) (x : J → F) : shift (x i) (shift t x) = x := by
    change shift t x + (x i - shift t x i) • e = x
    rw [at_i]
    simp [shift, add_assoc, ← add_smul]
  have in_H (t : F) (x : J → F) (hx : x ∈ H) : shift t x ∈ H :=
    H.add_mem hx (H.smul_mem _ he)
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun p => (⟨p.2.val i, p.2.property.1⟩, ⟨shift p.1 p.2, in_H _ _ p.2.property.2⟩)
    invFun := fun p => (p.2.val i, ⟨shift p.1 p.2, by rw [at_i]; exact p.1.property,
      in_H _ _ p.2.property⟩)
    left_inv := fun _ => Prod.ext (at_i _ _) (Subtype.ext (inv _ _))
    right_inv := fun _ => Prod.ext (Subtype.ext (at_i _ _)) (Subtype.ext (inv _ _)) }

private theorem dir_zero {C : Set (J → F)} (h : 0 ∈ C) :
    (affineSpan F C).direction = Submodule.span F C := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right F h]
  simp

/-- At equality, exchanging any two distinct nonzero letters in one coordinate
produces a perfect code whose affine rank drops under the same relabeling. -/
theorem pair_swap_sharp [Fintype J] [Fintype F] (H : Submodule F (J → F))
    (hp : Perfect (H : Set (J → F))) (hq : 3 < Fintype.card F) (hn : 2 ≤ Fintype.card J)
    (i : J) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    let f := relabel (Equiv.refl J) (pairSwap i a b)
    let C := f '' (H : Set (J → F))
    Perfect C ∧
    Fintype.card F * Nat.card (↥(C ∩ (H : Set (J → F)))) =
      (Fintype.card F - 2) * Nat.card H ∧
    f '' C = (H : Set (J → F)) ∧
    Module.finrank F (affineSpan F (f '' C)).direction <
      Module.finrank F (affineSpan F C).direction := by
  let f := flipAt i a b
  let C := f '' (H : Set (J → F))
  let T := ({a, b} : Set F)ᶜ
  have ht : Nat.card T = Fintype.card F - 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hab, Nat.card_eq_fintype_card]
  have h0 : (0 : F) ∈ T := by simp [T, Ne.symm ha, Ne.symm hb]
  have hundo : f '' C = (H : Set (J → F)) := by
    unfold C
    rw [Set.image_image]
    simp [f, flip_twice]
  obtain ⟨e, he, hi⟩ := has_one H hp hn i
  refine ⟨flip_perfect hp i a b, ?_, hundo, ?_⟩
  · have hu := uniform_count H i T e he hi
    rw [ht, Nat.card_eq_fintype_card (α := F)] at hu
    change Fintype.card F * Nat.card (↥((flipAt i a b '' (H : Set (J → F))) ∩
      (H : Set (J → F)))) = _
    rw [overlap_set hp i hab]
    exact hu
  · have kept (x : J → F) (hx : x ∈ H) (htx : x i ∈ T) : x ∈ C :=
      ⟨x, hx, stays htx⟩
    change Module.finrank F (affineSpan F (f '' C)).direction <
      Module.finrank F (affineSpan F C).direction
    rw [hundo, dir_zero (show 0 ∈ (H : Set (J → F)) from H.zero_mem), Submodule.span_eq,
      dir_zero (kept 0 H.zero_mem h0)]
    apply Submodule.finrank_lt_finrank_of_lt
    constructor
    · intro x hx
      by_cases hz : x i = 0
      · exact Submodule.subset_span (kept x hx (hz.symm ▸ h0))
      have hsize : 1 < Fintype.card T := by
        rw [← Nat.card_eq_fintype_card, ht]
        omega
      obtain ⟨t, ht0⟩ := Fintype.exists_ne_of_one_lt_card hsize (⟨0, h0⟩ : T)
      have htne : t.val ≠ 0 := fun h => ht0 (Subtype.ext h)
      let r := t.val / x i
      have hr : r ≠ 0 := div_ne_zero htne hz
      have hri : (r • x) i = t.val := div_mul_cancel₀ _ hz
      have hkeep := kept _ (H.smul_mem r hx) (hri.symm ▸ t.property)
      have hmem := (Submodule.span F C).smul_mem r⁻¹ (Submodule.subset_span hkeep)
      rwa [inv_smul_smul₀ hr] at hmem
    · intro hle
      have hae := H.smul_mem a he
      have hbad : f (a • e) ∈ H := hle (Submodule.subset_span ⟨a • e, hae, rfl⟩)
      have hEq := near_unique hp hbad hae i (fun _ hj => flip_away i a b _ hj)
      have hval := congrFun hEq i
      unfold f at hval
      rw [flip_here] at hval
      simp [hi, Ne.symm hab] at hval

end RankKernel
