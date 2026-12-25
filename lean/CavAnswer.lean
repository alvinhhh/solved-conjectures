import CavRows
import CavClosure
import CavTwo
import CavQuotient
import Mathlib.FieldTheory.Finite.GaloisField

/-! Three-homogeneous trades in binary addition tables. -/
namespace BinaryTrade

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def Represented {A : Type} (D : A → A → Prop) (f : A → A → A) (n : ℕ) : Prop :=
  ∃ r c s : A → Cube n, Function.Injective r ∧ Function.Injective c ∧
    Function.Injective s ∧ ∀ i j, D i j → r i + c j = s (f i j)

/-- Each constituent may use its own three label maps. Even the active rows
alone cannot be labelled injectively in a binary space of lower dimension. -/
def Solution (n : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (R : A → Prop) (D : A → A → Prop) (w b : A → A → A),
    (∃ r c, D r c) ∧ Mate D w b ∧ Regular R D w ∧ Regular R D b ∧
    Minimal D w ∧ Minimal D b ∧ Represented D w n ∧ Represented D b n ∧
    ∀ m : ℕ, m < n → ∀ f : {x // R x} → Cube m, ¬ Function.Injective f

variable {A : Type} {R : A → Prop} {D : A → A → Prop} {w b : A → A → A} {n : ℕ}

theorem Represented.latin (h : Represented D w n) : Latin D w := by
  obtain ⟨r,c,s,hr,hc,_,e⟩ := h
  constructor
  · intro i j k a d h
    apply hc
    exact add_left_cancel ((e _ _ a).trans ((congrArg s h).trans (e _ _ d).symm))
  · intro i k j a d h
    apply hr
    exact add_right_cancel ((e _ _ a).trans ((congrArg s h).trans (e _ _ d).symm))

private theorem finish [Fintype A] [Fintype {x // R x}] (h : Layout R D w b)
    (hw : Represented D w n) (hb : Represented D b n)
    (hc : 2 ^ (n - 1) < Fintype.card {x // R x}) : Solution n := by
  obtain ⟨p,u,v,i,j⟩ := resolved h hw.latin hb.latin
  refine ⟨A,inferInstance,R,D,w,b,?_,p,u,v,i,j,hw,hb,?_⟩
  · obtain ⟨⟨a,ha⟩⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨c,_,_,_,_,_,he⟩ := (u.2 a ha).1
    exact ⟨a,c,(he c).mpr (Or.inl rfl)⟩
  · intro m hm f hf
    have e := Fintype.card_le_of_injective f hf
    rw [show Fintype.card (Cube m) = 2 ^ m by
      change Fintype.card (Fin m → ZMod 2) = _
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]] at e
    exact hc.not_ge (e.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem small : Solution 2 := by
  obtain ⟨D,w,b,h,e⟩ := rank_two
  apply finish h (e w (.inl rfl)) (e b (.inr rfl))
  decide

/-- The required parameter from the trace-zero theorem. -/
def Parameter (n : ℕ) : Prop :=
  ∃ x : GaloisField 2 n, x * (1+x) ≠ 0 ∧ x * (1+x) ≠ 1 ∧
    ∀ t, t ≠ 0 → ∃ k : ℕ, (x * (1+x))^k = t

theorem large (hn : 3 ≤ n) (hp : Parameter n) : Solution n := by
  classical
  let F := GaloisField 2 n
  let _ : Fintype F := Fintype.ofFinite F
  let e : F ≃+ Cube n := (Module.finBasisOfFinrankEq (ZMod 2) F
    (GaloisField.finrank 2 (by omega : n ≠ 0))).equivFun.toAddEquiv
  obtain ⟨x,hx,he,p⟩ := hp
  obtain ⟨y,z,h⟩ := wheel_exists hx he
  have hw : Represented (cells x y z) (fun i j => i+j) n :=
    ⟨e,e,e,e.injective,e.injective,e.injective,fun i j _ => (map_add e i j).symm⟩
  have hb : Represented (cells x y z) alternate n := by
    have hi : Function.Injective (fun t : F => e t⁻¹) := e.injective.comp inv_injective
    refine ⟨_,_,_,hi,hi,hi,?_⟩
    intro i j _
    exact (map_add e i⁻¹ j⁻¹).symm.trans (congrArg e (inv_inv (i⁻¹ + j⁻¹)).symm)
  apply finish (h.layout p) hw hb
  have c : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n (by omega)
  change 2 ^ (n-1) < Fintype.card {x : F // ¬ x = 0}
  rw [Fintype.card_subtype_compl (fun x : F => x = 0), Fintype.card_subtype_eq, c]
  have t : 2 ^ n = 2 ^ (n-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have l : 2 ^ 1 ≤ 2 ^ (n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem parameter (hn : 3 ≤ n) : Parameter n := by
  have hc : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n (by omega)
  have hl : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply field_input (F := GaloisField 2 n) (hc.symm ▸ hl)
  rw [Nat.card_units,hc]
  refine ⟨2^(n-1)-1,?_⟩
  have e : 2 ^ n = 2 ^ (n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- Each of two minimal, three-homogeneous mates has exactly the prescribed
least binary rank, for every rank starting at two. -/
theorem answer (n : ℕ) (hn : 2 ≤ n) : Solution n := by
  rcases hn.eq_or_lt with h | h
  · exact h ▸ small
  · exact large h (parameter h)

end BinaryTrade

#print axioms BinaryTrade.Cube
#print axioms BinaryTrade.Represented
#print axioms BinaryTrade.Solution
#print axioms BinaryTrade.Represented.latin
#print axioms BinaryTrade.small
#print axioms BinaryTrade.Parameter
#print axioms BinaryTrade.large
#print axioms BinaryTrade.parameter
#print axioms BinaryTrade.answer
