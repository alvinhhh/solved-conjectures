import SpiderTreeIso
import SpiderArms
import SpiderProperties

/-! # Connected forcing sets of finite trees

Transport the sets themselves through the tree decomposition before applying
the profile maximum. Each stem vertex contributes a group, even if it has no arms.
-/

open SimpleGraph Multiset
open scoped Classical

namespace Spider

variable {V : Type*} {T : SimpleGraph V}

/-- A labelled presentation of the original graph. The tip map identifies
the arms with the actual leaves, and every good set contains the stem. -/
structure TreeProfile (T : SimpleGraph V) where
  S : Type
  A : S → Type
  finS : Fintype S
  finA : ∀ s, Fintype (A s)
  d : ∀ s, A s → ℕ
  pos : ∀ s a, 0 < d s a
  stem : SimpleGraph S
  tree : stem.IsTree
  iso : T ≃g armGraph d stem
  leaves : Sigma A ≃ {v // Nat.card (T.neighborSet v) = 1}
  tip_eq : ∀ s a, iso.symm (armV d s a ⟨d s a - 1, Nat.sub_lt (pos s a) Nat.one_pos⟩) =
    (leaves ⟨s, a⟩).val
  forced : ∀ B, Good (armGraph d stem) B → ContainsStem d B

attribute [instance] TreeProfile.finS TreeProfile.finA

namespace TreeProfile

variable (P : TreeProfile T)

/-- Transport uses the image of a vertex subset, with no choice of ordering. -/
def goodEquiv : {B : Set V // Good T B} ≃ StemGoodSets P.d P.stem :=
  P.iso.toEquiv.setCongr.subtypeEquiv fun B => by
    change Good T B ↔ ContainsStem P.d (P.iso '' B) ∧ Good (armGraph P.d P.stem) (P.iso '' B)
    rw [good_iff_iso P.iso]
    exact ⟨fun h => ⟨P.forced _ h, h⟩, And.right⟩

theorem valid : Valid (Nat.card V) (Nat.card {v // Nat.card (T.neighborSet v) = 1}) (G P.d) := by
  have hn : Nat.card V = Fintype.card (ArmVertex P.d) :=
    (Nat.card_congr P.iso.toEquiv).trans Nat.card_eq_fintype_card
  have hp : Nat.card {v // Nat.card (T.neighborSet v) = 1} = Fintype.card (Sigma P.A) :=
    (Nat.card_congr P.leaves.symm).trans Nat.card_eq_fintype_card
  rw [hn, hp]
  exact valid_G P.d P.pos

theorem count : (Nat.card {B : Set V // Good T B} : ℚ) = C (G P.d) := by
  rw [Nat.card_congr P.goodEquiv, Nat.card_eq_fintype_card]
  exact card_stemGoodSets P.d P.stem P.tree.connected P.pos

/-- The bound and its rigidity hold for any such presentation of the tree. -/
theorem maximum {n p : ℕ} {D : Group}
    (horder : Nat.card V = n) (hleaves : Nat.card {v // Nat.card (T.neighborSet v) = 1} = p)
    (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n) (hD : Valid n p (D ::ₘ 0)) (bD : Bal D) :
    (Nat.card {B : Set V // Good T B} : ℚ) ≤ F D ∧
    ((Nat.card {B : Set V // Good T B} : ℚ) = F D ↔
      G P.d = D ::ₘ 0 ∨ (n = p * H p + 2 ∧ G P.d = twins p)) := by
  have hv := P.valid
  rw [horder, hleaves] at hv
  rw [P.count]
  obtain ⟨hle, heq⟩ := Spider.maximum hp hn hD bD hv
  refine ⟨hle, heq.trans (or_congr Iff.rfl (and_congr Iff.rfl ?_))⟩
  exact ⟨tie_unique, fun h => h.symm ▸ (twins_ok hp).2.1⟩

/-- The equality criterion can also be stated independently of the choice of D. -/
theorem eq_iff {n p : ℕ} {D : Group}
    (horder : Nat.card V = n) (hleaves : Nat.card {v // Nat.card (T.neighborSet v) = 1} = p)
    (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n) (hD : Valid n p (D ::ₘ 0)) (bD : Bal D) :
    (Nat.card {B : Set V // Good T B} : ℚ) = F D ↔
      (∃ X, G P.d = X ::ₘ 0 ∧ Bal X) ∨ (n = p * H p + 2 ∧ G P.d = twins p) := by
  refine (P.maximum horder hleaves hp hn hD bD).2.trans (or_congr ?_ Iff.rfl)
  refine ⟨fun h => ⟨D, h, bD⟩, ?_⟩
  rintro ⟨X, hX, bX⟩
  have hv := P.valid
  rw [horder, hleaves, hX] at hv
  rwa [same_spider hv hD bX bD] at hX

/-- All branch vertices map into the stem, since each arm vertex has degree one or two. -/
theorem branch_is_stem {x : V}
    (hx : 3 ≤ Nat.card (T.neighborSet x)) : ∃ s, P.iso x = stemV P.d s := by
  rw [Nat.card_congr (P.iso.mapNeighborSet x)] at hx
  generalize P.iso x = u at hx ⊢
  rcases u with s | ⟨s, a, i⟩
  · exact ⟨s, rfl⟩
  · change 3 ≤ Nat.card ((armGraph P.d P.stem).neighborSet (armV P.d s a i)) at hx
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, degree_armV] at hx
    split at hx <;> omega

end TreeProfile

variable [Finite V]

/-- A single presentation accounts for both graph parameters and the full count. -/
theorem tree_profile (ht : T.IsTree)
    (hl : 5 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    ∃ P : TreeProfile T,
      Valid (Nat.card V) (Nat.card {v // Nat.card (T.neighborSet v) = 1}) (G P.d) ∧
      (Nat.card {B : Set V // Good T B} : ℚ) = C (G P.d) := by
  obtain ⟨S, A, d, K, e, L, pos, hS, _, hK, hA, tip, _, forced⟩ := tree_armGraph_iso ht hl
  let P : TreeProfile T :=
    ⟨S, A, Fintype.ofFinite S, fun s => Fintype.ofFinite (A s), d, pos, K, hK, e, L, tip, forced⟩
  exact ⟨P, P.valid, P.count⟩

/-- The same labelled profile works simultaneously for every valid balanced
comparison group. The extra maximizer at the threshold is exactly the twin profile. -/
theorem tree_maximum {n p : ℕ} (ht : T.IsTree)
    (horder : Nat.card V = n) (hleaves : Nat.card {v // Nat.card (T.neighborSet v) = 1} = p)
    (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n) :
    ∃ P : TreeProfile T, Valid n p (G P.d) ∧
      (Nat.card {B : Set V // Good T B} : ℚ) = C (G P.d) ∧
      ∀ D : Group, Valid n p (D ::ₘ 0) → Bal D →
        (Nat.card {B : Set V // Good T B} : ℚ) ≤ F D ∧
        ((Nat.card {B : Set V // Good T B} : ℚ) = F D ↔
          G P.d = D ::ₘ 0 ∨ (n = p * H p + 2 ∧ G P.d = twins p)) := by
  obtain ⟨P, hv, hc⟩ := tree_profile ht (hleaves.symm ▸ hp)
  rw [horder, hleaves] at hv
  exact ⟨P, hv, hc, fun _ hD bD => P.maximum horder hleaves hp hn hD bD⟩

/-- Above the threshold, two distinct branch vertices preclude equality.
The hypotheses and conclusion refer only to the original tree and the comparator. -/
theorem tree_strict_of_two_branches {n p : ℕ} {D : Group} (ht : T.IsTree)
    (horder : Nat.card V = n) (hleaves : Nat.card {v // Nat.card (T.neighborSet v) = 1} = p)
    (hp : 5 ≤ p) (hn : p * H p + 3 ≤ n)
    {x y : V} (hxy : x ≠ y) (hx : 3 ≤ Nat.card (T.neighborSet x))
    (hy : 3 ≤ Nat.card (T.neighborSet y)) (hD : Valid n p (D ::ₘ 0)) (bD : Bal D) :
    (Nat.card {B : Set V // Good T B} : ℚ) < F D := by
  obtain ⟨P, _, _, bound⟩ := tree_maximum ht horder hleaves hp (by omega)
  obtain ⟨s, hs⟩ := P.branch_is_stem hx
  obtain ⟨t, ht'⟩ := P.branch_is_stem hy
  have hst : s ≠ t := fun h => hxy (P.iso.injective (hs.trans (h ▸ ht'.symm)))
  have hcard : 1 < Fintype.card P.S := Fintype.one_lt_card_iff.mpr ⟨s, t, hst⟩
  obtain ⟨hle, heq⟩ := bound D hD bD
  refine lt_of_le_of_ne hle fun h => ?_
  rcases heq.mp h with hsingle | ⟨htie, _⟩
  · rw [← card_G P.d, hsingle, card_cons, card_zero] at hcard
    exact (lt_irrefl 1) hcard
  · omega

end Spider

#print axioms Spider.TreeProfile.goodEquiv
#print axioms Spider.TreeProfile.valid
#print axioms Spider.TreeProfile.count
#print axioms Spider.TreeProfile.maximum
#print axioms Spider.TreeProfile.eq_iff
#print axioms Spider.tree_profile
#print axioms Spider.tree_maximum
#print axioms Spider.TreeProfile.branch_is_stem
#print axioms Spider.tree_strict_of_two_branches
