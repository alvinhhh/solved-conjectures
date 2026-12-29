import TightIsomorphism
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting all completion classes for one fixed successful labeling,
with changes of origin allowed but no relabeling of the input or moves. -/

namespace TightCayley.Pattern

variable {V D : Type} (P : Pattern V D)

structure Completion where
  H : Type
  [group : AddCommGroup H]
  [finite : Finite H]
  E : P.Layout H
  hw : E.Boundary

variable {P}
attribute [local instance] Completion.group Completion.finite

namespace Completion

variable (X Y : P.Completion) (B : P.Sides) (a : B.I) (r : B.L)

def Same : Prop := ∃ e : X.H ≃ Y.H, X.E.Fixes Y.E e

noncomputable def code : B.L := X.E.wind B a X.hw r

theorem classified [Finite V] (hc : P.Connected) :
    X.Same Y ↔ X.code B a r = Y.code B a r := by
  have x : X.E.Key a r (X.code B a r) := X.E.wind_key B a X.hw r
  have y : Y.E.Key a r (Y.code B a r) := Y.E.wind_key B a Y.hw r
  constructor
  · rintro ⟨e,he⟩
    exact (Y.E.key_exists B a Y.hw r).unique (X.E.transported Y.E B a he x) y
  · intro h
    exact ((X.E.endpoint_classification Y.E B a hc X.hw Y.hw x y).mpr h).exists

theorem onto [Finite V] (hc : P.Connected) (ha : B.Commutes a) :
    Function.Surjective (fun X : P.Completion => X.code B a r) := by
  intro u
  obtain ⟨A,G,h,E,hw,hu⟩ := B.every_key a hc ha r u
  exact ⟨{H := A, group := G, finite := h, E := E, hw := hw},(E.key_exists B a hw r).unique (E.wind_key B a hw r) hu⟩

def fixing : Setoid P.Completion where
  r := Same
  iseqv := by
    constructor
    · intro X
      exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
    · rintro X Y ⟨e,he,hs⟩
      refine ⟨e.symm,fun x => ?_,fun w s => ?_⟩
      · rw [← he,e.symm_apply_apply]
      · apply e.injective
        rw [e.apply_symm_apply,hs,e.apply_symm_apply]
    · rintro X Y Z ⟨e,he,hs⟩ ⟨f,hf,ht⟩
      refine ⟨e.trans f,fun x => ?_,fun w s => ?_⟩
      · rw [Equiv.trans_apply,he,hf]
      · rw [Equiv.trans_apply,hs,ht,Equiv.trans_apply]

theorem parametrization [Finite V] (hc : P.Connected) (ha : B.Commutes a) (r : B.L) :
    Nonempty (Quotient (fixing (P := P)) ≃ B.L) := by
  let f := fun X : P.Completion => X.code B a r
  let g : Quotient (fixing (P := P)) → B.L :=
    Quotient.lift f fun X Y h => (X.classified Y B a r hc).mp h
  have inj : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun X Y h => Quotient.sound ((X.classified Y B a r hc).mpr h)
  have sur : Function.Surjective g := by
    intro u
    obtain ⟨X,h⟩ := onto B a r hc ha u
    exact ⟨Quotient.mk _ X,h⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩⟩

theorem endpoint_count [Finite V] [Nonempty V] (hc : P.Connected) (ha : B.Commutes a) :
    Nat.card (Quotient (fixing (P := P))) = Nat.card V / 2 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨e⟩ := parametrization B a hc ha (B.index a x)
  have sides : B.L ⊕ B.R ≃ V := Equiv.sumCompl B.left
  have count := Nat.card_congr sides
  rw [Nat.card_sum,← Nat.card_congr (B.matching a)] at count
  rw [Nat.card_congr e]
  omega

end Completion
end TightCayley.Pattern
