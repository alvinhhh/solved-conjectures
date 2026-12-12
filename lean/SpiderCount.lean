import Spider
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting prefix choices on labelled arms

This is the counting step of §1 of the Wang spider threshold proof. The data
are the arms at each stem vertex and their lengths. No tree or forcing
hypotheses enter the enumeration. Empty groups remain in the profile.
-/

namespace Spider
open scoped Classical

/-- One prefix length per arm, with at most one empty prefix. -/
abbrev GroupChoices {I : Type*} (l : I → ℕ) :=
  { f : ∀ i, Fin (l i + 1) // ∀ i j, f i = 0 → f j = 0 → i = j }

/-- Arm lengths with multiplicities, even when several arms have the same length. -/
def lengths {I : Type*} [Fintype I] (l : I → ℕ) : Group :=
  (Finset.univ : Finset I).val.map l

section ProfileData
variable {S : Type*} {A : S → Type*} (d : ∀ s, A s → ℕ)

/-- A prefix choice on every arm, subject to the local restriction at each stem vertex. -/
abbrev Choices :=
  { f : ∀ s a, Fin (d s a + 1) // ∀ s a b, f s a = 0 → f s b = 0 → a = b }

variable [Fintype S] [∀ s, Fintype (A s)]

/-- One group per stem vertex, including vertices with no arms. -/
def G : Profile := (Finset.univ : Finset S).val.map fun s => lengths (d s)

theorem card_G : (G d).card = Fintype.card S := by
  rw [G, Multiset.card_map]
  rfl

theorem card_join_G : (G d).join.card = Fintype.card (Sigma A) := by
  rw [Multiset.card_join, G, Multiset.map_map, Fintype.card_sigma]
  simp only [Function.comp_def, lengths, Multiset.card_map]
  rfl

theorem sum_join_G : (G d).join.sum = ∑ s, ∑ a, d s a := by
  rw [Multiset.sum_join, G, Multiset.map_map]
  rfl

theorem order_G : (G d).card + (G d).join.sum =
    Fintype.card (S ⊕ Σ s, Σ a, Fin (d s a)) := by
  simp only [card_G, sum_join_G, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

theorem pos_join_G (hd : ∀ s a, 0 < d s a) : Pos (G d).join := by
  intro x hx
  obtain ⟨X, hX, hx⟩ := Multiset.mem_join.mp hx
  obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hX
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hd s a

end ProfileData

section LocalCount
variable {I : Type*} (l : I → ℕ)

/-- The tag is `none` if all prefixes are nonempty and `some i` if arm `i` is empty. -/
abbrev TaggedChoices (t : Option I) :=
  { f : ∀ i, Fin (l i + 1) // ∀ i, f i = 0 ↔ t = some i }

def forgetTag : (Σ t, TaggedChoices l t) → GroupChoices l :=
  fun ⟨_, f, h⟩ => ⟨f, fun i j hi hj =>
    Option.some.inj (((h i).mp hi).symm.trans ((h j).mp hj))⟩

theorem forgetTag_bijective : Function.Bijective (forgetTag l) := by
  constructor
  · rintro ⟨t, f, h⟩ ⟨u, g, k⟩ he
    have e : f = g := congrArg Subtype.val he
    subst g
    have et : t = u := by
      cases t with
      | none =>
        cases u with
        | none => rfl
        | some j => exact (h j).mp ((k j).mpr rfl)
      | some i => exact ((k i).mp ((h i).mpr rfl)).symm
    subst u
    rfl
  · rintro ⟨f, h⟩
    by_cases z : ∃ i, f i = 0
    · obtain ⟨i, hi⟩ := z
      refine ⟨⟨some i, f, fun j => ⟨fun hj => congrArg some (h i j hi hj), ?_⟩⟩, rfl⟩
      intro e
      obtain rfl := Option.some.inj e
      exact hi
    · exact ⟨⟨none, f, fun i => ⟨fun hi => (z ⟨i, hi⟩).elim, fun e => nomatch e⟩⟩, rfl⟩

private theorem card_prefix (n : ℕ) (p : Prop) [Decidable p] :
    Fintype.card {x : Fin (n + 1) // x = 0 ↔ p} = if p then 1 else n := by
  by_cases h : p
  · simp [h]
  · simp only [h, iff_false, ite_false]
    rw [Fintype.card_subtype_compl (fun x : Fin (n + 1) => x = 0),
      Fintype.card_fin, Fintype.card_subtype_eq, Nat.add_sub_cancel]

variable [Fintype I]

theorem card_taggedChoices (t : Option I) :
    Fintype.card (TaggedChoices l t) = ∏ i, if t = some i then 1 else l i := by
  let e : TaggedChoices l t ≃ (∀ i, {x : Fin (l i + 1) // x = 0 ↔ t = some i}) :=
    Equiv.subtypePiEquivPi (β := fun i => Fin (l i + 1))
      (p := fun i x => x = 0 ↔ t = some i)
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_prefix (l i) (t = some i)

/-- Integer count before division. This identity also allows zero lengths. -/
theorem card_groupChoices_nat :
    Fintype.card (GroupChoices l) =
      (∏ i, l i) + ∑ j, ∏ i, if j = i then 1 else l i := by
  rw [← Fintype.card_of_bijective (forgetTag_bijective l), Fintype.card_sigma,
    Fintype.sum_option]
  simp [card_taggedChoices]

theorem card_groupChoices_empty [IsEmpty I] : Fintype.card (GroupChoices l) = 1 := by
  simp [card_groupChoices_nat]

theorem F_lengths :
    F (lengths l) = (∏ i, (l i : ℚ)) * (1 + ∑ i, (l i : ℚ)⁻¹) := by
  rw [F, P, R, lengths, Multiset.map_map, Multiset.map_map]
  rfl

theorem card_groupChoices (hl : ∀ i, 0 < l i) :
    (Fintype.card (GroupChoices l) : ℚ) = F (lengths l) := by
  rw [card_groupChoices_nat, Nat.cast_add, Nat.cast_prod, Nat.cast_sum,
    F_lengths, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_prod, ← Fintype.prod_ite_eq j (fun i => (l i : ℚ)⁻¹),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : j = i
  · simp [h, mul_inv_cancel₀ (show (l i : ℚ) ≠ 0 by exact_mod_cast (hl i).ne')]
  · simp [h]

end LocalCount

section GlobalCount
variable {S : Type*} {A : S → Type*} (d : ∀ s, A s → ℕ)

/-- Restrictions on different stem vertices are independent. -/
def choicesEquivPi : Choices d ≃ (∀ s, GroupChoices (d s)) :=
  Equiv.subtypePiEquivPi (β := fun s => ∀ a, Fin (d s a + 1))
    (p := fun _ f => ∀ a b, f a = 0 → f b = 0 → a = b)

variable [Fintype S] [∀ s, Fintype (A s)]

theorem C_G : C (G d) = ∏ s, F (lengths (d s)) := by
  rw [C, G, Multiset.map_map]
  rfl

/-- The count of all labelled prefix choices is exactly the profile objective. -/
theorem card_choices (hd : ∀ s a, 0 < d s a) :
    (Fintype.card (Choices d) : ℚ) = C (G d) := by
  rw [Fintype.card_congr (choicesEquivPi d), Fintype.card_pi, Nat.cast_prod, C_G]
  exact Finset.prod_congr rfl fun s _ => card_groupChoices (d s) (hd s)

/-- The indexed vertices and arms supply both size parameters of a valid profile. -/
theorem valid_G (hd : ∀ s a, 0 < d s a) :
    Valid (Fintype.card (S ⊕ Σ s, Σ a, Fin (d s a))) (Fintype.card (Sigma A)) (G d) :=
  ⟨pos_join_G d hd, card_join_G d, (Nat.add_comm _ _).trans (order_G d)⟩

open Multiset in
/-- Apply the permanent threshold to actual choices with two or more stem vertices. -/
theorem card_choices_lt {p n : ℕ} {D : Group} (hd : ∀ s a, 0 < d s a)
    (hArms : Fintype.card (Sigma A) = p)
    (hOrder : Fintype.card (S ⊕ Σ s, Σ a, Fin (d s a)) = n)
    (hs : 2 ≤ Fintype.card S) (hp : 5 ≤ p) (hn : p * H p + 3 ≤ n)
    (hv : Valid n p (D ::ₘ 0)) (hb : Bal D) :
    (Fintype.card (Choices d) : ℚ) < F D := by
  have hg := valid_G d hd
  rw [hArms, hOrder] at hg
  rw [card_choices d hd]
  exact ((threshold hp _).mpr hn).2 n le_rfl D hv hb (G d) hg
    (by rw [card_G]; exact hs)

end GlobalCount

#print axioms card_G
#print axioms card_join_G
#print axioms sum_join_G
#print axioms order_G
#print axioms pos_join_G
#print axioms forgetTag_bijective
#print axioms card_taggedChoices
#print axioms card_groupChoices_nat
#print axioms card_groupChoices_empty
#print axioms F_lengths
#print axioms C_G
#print axioms card_groupChoices
#print axioms choicesEquivPi
#print axioms card_choices
#print axioms valid_G
#print axioms card_choices_lt

end Spider
