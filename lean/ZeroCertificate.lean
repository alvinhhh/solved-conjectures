import ZeroPressure
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Parity

/-!
# The group sum and the absorbing zero

An additive quotient with one nonidentity involution and odd kernel has
nonvanishing projected sum. Ranks and potentials then obstruct complete
mappings of the entire Rees zero-matrix table.
-/

namespace ReesPressure

open Finset

variable {I J G A : Type} [Group G] [AddCommGroup A]

def zeroProduct (p : J → I → Option G) :
    Option (I × G × J) → Option (I × G × J) → Option (I × G × J)
  | some x, some y =>
    (p x.2.2 y.1).map (fun a => (x.1, x.2.1 * a * y.2.1, y.2.2))
  | _, _ => none

def HasMapping (p : J → I → Option G) : Prop :=
  ∃ f : Equiv.Perm (Option (I × G × J)), Function.Bijective (fun x => zeroProduct p x (f x))

theorem mapping_iff (p : J → I → Option G) :
    HasMapping p ↔ ∃ f t : Equiv.Perm (I × G × J), Transversal p f t := by
  constructor
  · rintro ⟨F, hb⟩
    let T := Equiv.ofBijective _ hb
    refine ⟨F.removeNone, T.removeNone, ?_⟩
    intro x
    have hn : zeroProduct p (some x) (F (some x)) ≠ none := by
      intro he
      have : some x = none := hb.1 (show zeroProduct p (some x) (F (some x)) =
        zeroProduct p none (F none) from he)
      contradiction
    have hf : ∃ y, F (some x) = some y := by
      cases he : F (some x) with
      | none => exact False.elim (hn (by rw [he]; rfl))
      | some y => exact ⟨y, rfl⟩
    rw [← F.removeNone_some hf] at hn
    cases ha : p x.2.2 (F.removeNone x).1 with
    | none => exact False.elim (hn (by simp [zeroProduct, ha]))
    | some a =>
      refine ⟨a, rfl, ?_⟩
      have he : T (some x) = some (x.1, x.2.1 * a * (F.removeNone x).2.1,
          (F.removeNone x).2.2) := by
        change zeroProduct p (some x) (F (some x)) = _
        rw [← F.removeNone_some hf]
        simp [zeroProduct, ha]
      exact Option.some.inj ((T.removeNone_some ⟨_, he⟩).trans he)
  · rintro ⟨f, t, ht⟩
    refine ⟨f.optionCongr, ?_⟩
    have h : (fun x => zeroProduct p x (f.optionCongr x)) = t.optionCongr := by
      funext x
      cases x with
      | none => rfl
      | some x =>
        obtain ⟨a, ha, he⟩ := ht x
        change zeroProduct p (some x) (some (f x)) = some (t x)
        simp [zeroProduct, ha, he]
    rw [h]
    exact t.optionCongr.bijective


private theorem odd_copies {n : ℕ} {b : A} (h : Odd n) (hb : b + b = 0) : n • b = b := by
  obtain ⟨k, rfl⟩ := h
  rw [add_nsmul, mul_nsmul, two_nsmul, hb, nsmul_zero, one_nsmul, zero_add]

variable [Fintype G] [Fintype A]

theorem quotient_sum (b : A) (hb : b + b = 0)
    (hu : ∀ a : A, a + a = 0 → a ≠ 0 → a = b) :
    ∑ a : A, a = b := by
  classical
  have hneg : -b = b := neg_eq_of_add_eq_zero_left hb
  have hz : ∑ a ∈ univ.erase b, a = (0 : A) := by
    apply sum_involution (fun a _ => -a)
    · intro a _
      exact add_neg_cancel a
    · intro a ha hn he
      exact (mem_erase.mp ha).1 (hu a ((congrArg (a + ·) he.symm).trans (add_neg_cancel a)) hn)
    · intro a _
      exact neg_neg a
    · intro a ha
      exact mem_erase.mpr ⟨fun h => (mem_erase.mp ha).1
        ((neg_neg a).symm.trans ((congrArg Neg.neg h).trans hneg)), mem_univ _⟩
  exact (add_sum_erase univ (fun a : A => a) (mem_univ b)).symm.trans
    (by rw [hz, add_zero])

variable [DecidableEq A]

private theorem projected_sum (π : G → A) (hπ : ∀ a b, π (a * b) = π a + π b)
    (hs : Function.Surjective π) (hk : Odd (Fintype.card {x : G // π x = 0}))
    (b : A) (hb : b + b = 0) (hu : ∀ a : A, a + a = 0 → a ≠ 0 → a = b) :
    ∑ x : G, π x = b := by
  choose s hsec using hs
  let e : {x : G // π x = 0} × A ≃ G :=
    { toFun := fun z => z.1.1 * s z.2
      invFun := fun x => (⟨x * (s (π x))⁻¹, by
        have ht : π (x * (s (π x))⁻¹) + π x = π x := by
          conv_lhs => rhs; rw [← hsec (π x)]
          rw [← hπ, inv_mul_cancel_right]
        exact add_right_cancel (ht.trans (zero_add _).symm)⟩, π x)
      left_inv := by
        rintro ⟨⟨x,hx⟩, a⟩
        apply Prod.ext
        · apply Subtype.ext
          simp [hπ, hx, hsec]
        · simp [hπ, hx, hsec]
      right_inv := fun x => inv_mul_cancel_right x _ }
  rw [← Equiv.sum_comp e π, Fintype.sum_prod_type]
  have he (x : {x : G // π x = 0}) : (∑ a : A, π (e (x,a))) = b := by
    change (∑ a : A, π (x.1 * s a)) = b
    simp only [hπ, x.property, hsec, zero_add]
    exact quotient_sum b hb hu
  simp only [he, sum_const, card_univ]
  exact odd_copies hk hb

variable [Fintype I] [Fintype J]

theorem obstruction (p : J → I → Option G)
    (π : G → A) (hπ : ∀ a b, π (a * b) = π a + π b)
    (hs : Function.Surjective π) (hk : Odd (Fintype.card {x : G // π x = 0}))
    (b : A) (hb : b + b = 0) (hne : b ≠ 0)
    (hu : ∀ a : A, a + a = 0 → a ≠ 0 → a = b)
    (hi : Odd (Fintype.card I)) (hj : Odd (Fintype.card J))
    (r : J → ℕ) (c : I → ℕ) (ρ : Equiv.Perm (I × J))
    (hr : ∀ z, r z.2 = c (ρ z).1)
    (hdir : ∀ j i a, p j i = some a → r j ≤ c i)
    (u : J → A) (v : I → A)
    (hlabel : ∀ j i a, p j i = some a → r j = c i → π a = v i - u j) :
    ¬ HasMapping p := by
  intro hm
  obtain ⟨f, t, ht⟩ := (mapping_iff p).mp hm
  have hn : (∑ x : I × G × J, π x.2.1) ≠ 0 := by
    have hinner : (∑ g : G, ∑ _ : J, π g) = b := by
      rw [sum_comm]
      simp only [projected_sum π hπ hs hk b hb hu, sum_const, card_univ]
      exact odd_copies hj hb
    simp only [Fintype.sum_prod_type, hinner]
    rw [sum_const, card_univ, odd_copies hi hb]
    exact hne
  have hkill : ∀ a : A, Fintype.card G • a = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := hs a
    have H := Equiv.sum_comp (Equiv.mulRight x) π
    change (∑ y : G, π (y * x)) = ∑ y : G, π y at H
    simp only [hπ, sum_add_distrib, sum_const, card_univ] at H
    exact add_left_cancel (H.trans (add_zero _).symm)
  exact no_transversal p π hπ hn hkill r c ρ hr hdir u v hlabel f t ht

end ReesPressure

#print axioms ReesPressure.mapping_iff
#print axioms ReesPressure.quotient_sum
#print axioms ReesPressure.obstruction

#print axioms ReesPressure.zeroProduct
#print axioms ReesPressure.HasMapping
