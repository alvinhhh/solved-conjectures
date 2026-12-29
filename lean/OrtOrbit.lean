import OrtPencil
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# From a whole-row change to one connected pattern

The definition of orthogonality tests injectivity of the superposed cells.
Support means the rows actually moved, allowing a permutation to contain
several orbits.
-/

open Finset Polynomial

namespace RowTrade

variable {α : Type*}

private theorem restrictPerm {m : ℕ} (x : Fin m → α) (hx : Function.Injective x)
    (f : Equiv.Perm α) (hf : ∀ i, ∃ j, x j = f (x i)) :
    ∃ P : Equiv.Perm (Fin m), ∀ i, x (P i) = f (x i) := by
  choose p hp using hf
  have hinj : Function.Injective p := by
    intro i j he
    apply hx
    apply f.injective
    rw [← hp i, ← hp j, he]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩

private def Stable (f g : Equiv.Perm α) (s : Finset α) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, f a ∈ s ∧ g a ∈ s

private theorem connected_piece (f g : Equiv.Perm α) (S : Finset α) (hS : Stable f g S) :
    ∃ (m : ℕ) (_ : m ≤ S.card) (P Q : Equiv.Perm (Fin m)) (_ : Connected P Q)
      (b : Fin m) (x : Fin m → α), Function.Injective x ∧ x b ∈ S ∧
        (∀ i, x (P i) = f (x i)) ∧ (∀ i, x (Q i) = g (x i)) := by
  classical
  let pool := S.powerset.filter (Stable f g)
  have hpool : pool.Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), hS⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image pool Finset.card hpool
  obtain ⟨hsub,hsne,hclose⟩ := mem_filter.mp hs
  have hle := mem_powerset.mp hsub
  let e := s.equivFin.symm
  let x : Fin s.card → α := fun i => (e i).val
  have hx : Function.Injective x :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hxmem (i) : x i ∈ s := (e i).property
  have honto (a) (ha : a ∈ s) : ∃ i, x i = a := by
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨P,hP⟩ := restrictPerm x hx f
    (fun i => honto _ (hclose _ (hxmem i)).1)
  obtain ⟨Q,hQ⟩ := restrictPerm x hx g
    (fun i => honto _ (hclose _ (hxmem i)).2)
  obtain ⟨a,ha⟩ := hsne
  obtain ⟨b,_⟩ := honto a ha
  refine ⟨s.card, card_le_card hle, P, Q, ?_, b, x, hx, hle (hxmem b), hP, hQ⟩
  intro U hUP hUQ i j hi
  let w := s.filter (fun a => ∃ k, x k = a ∧ U k)
  have hws : w ⊆ s := filter_subset _ _
  have hw : Stable f g w := by
    refine ⟨⟨x i, mem_filter.mpr ⟨hxmem i, i, rfl, hi⟩⟩, ?_⟩
    intro a ha
    obtain ⟨has,k,hk,hu⟩ := mem_filter.mp ha
    subst a
    exact ⟨mem_filter.mpr ⟨(hclose _ has).1, P k, hP k, hUP k hu⟩,
      mem_filter.mpr ⟨(hclose _ has).2, Q k, hQ k, hUQ k hu⟩⟩
  have hwe : w = s := eq_of_subset_of_card_le hws
    (hmin w (mem_filter.mpr ⟨mem_powerset.mpr (hws.trans hle), hw⟩))
  have hj : x j ∈ w := hwe.symm ▸ hxmem j
  obtain ⟨_,l,hl,hul⟩ := mem_filter.mp hj
  exact hx hl ▸ hul

variable {K : Type*} [Field K]

def Orthogonal (π : Equiv.Perm K) (k : K) : Prop :=
  Function.Injective (fun z : K × K => (π z.1 + z.2, k * z.1 + z.2))

theorem orthogonal_iff (π : Equiv.Perm K) (k : K) :
    Orthogonal π k ↔ Function.Injective (fun a => k * a - π a) := by
  constructor
  · intro h a b he
    have heq : (a,-π a) = (b,-π b) := by
      apply h
      exact Prod.ext (by simp) (by simpa only [sub_eq_add_neg] using he)
    exact congrArg Prod.fst heq
  · rintro h ⟨a,c⟩ ⟨b,d⟩ he
    change (π a + c, k * a + c) = (π b + d, k * b + d) at he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    have hab : a = b := by
      apply h
      change k * a - π a = k * b - π b
      linear_combination hv - hu
    subst b
    rw [add_left_cancel hu]

variable [Fintype K] [DecidableEq K]

def moved (π : Equiv.Perm K) : Finset K := univ.filter fun a => π a ≠ a

theorem bounded_pattern (π : Equiv.Perm K) (k : K) (hk : k ≠ 1)
    (ho : Orthogonal π k) (hne : π ≠ 1) :
    ∃ m ≤ (moved π).card, ∃ P Q : Equiv.Perm (Fin m), Connected P Q ∧
      ∃ b : Fin m, eval₂ (Int.castRingHom K) k (pattern P Q b) = 0 := by
  let d := k - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hk
  let f := fun a => (k * a - π a) / d
  have hf : Function.Injective f := by
    intro a b he
    apply (orthogonal_iff π k).mp ho
    simpa only [f, div_mul_cancel₀ _ hd] using congrArg (fun z => z * d) he
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have eq (a : K) : k * a - π a = (k-1) * τ a :=
    (mul_div_cancel₀ _ hd).symm
  have ht (a : K) : τ a = a → π a = a := by
    intro he
    have h := eq a
    rw [he] at h
    linear_combination -h
  have hS : Stable π τ (moved π) := by
    constructor
    · by_contra hs
      apply hne
      ext a
      by_contra ha
      exact hs ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    · intro a ha
      have hpa := (mem_filter.mp ha).2
      refine ⟨mem_filter.mpr ⟨mem_univ _, fun h => hpa (π.injective h)⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      intro h
      apply hpa
      apply ht
      apply τ.injective
      apply mul_left_cancel₀ hd
      change (k-1) * τ (τ a) = (k-1) * τ a
      rw [← eq (τ a), h]
      ring
  obtain ⟨m,hm,P,Q,hc,b,x,_,hb,hP,hQ⟩ := connected_piece π τ (moved π) hS
  refine ⟨m,hm,P,Q,hc,b,row_zero P Q b k x ⟨P b, ?_⟩ ?_⟩
  · rw [hP b]
    exact (mem_filter.mp hb).2
  · intro i
    rw [hP i, hQ i]
    exact eq _

end RowTrade

#print axioms RowTrade.orthogonal_iff
#print axioms RowTrade.bounded_pattern
