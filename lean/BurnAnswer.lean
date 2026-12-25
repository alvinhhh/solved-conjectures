import BurnAffine
import BurnLift

namespace TripleBurn

/-- A system admitting the ordinary point model of a finite affine geometry over F₃. -/
def IsAffine {X : Type} (s : Op X) : Prop :=
  ∃ (d : ℕ) (e : X ≃ (Fin d → F)), ∀ x y, e (s x y) = affine (e x) (e y)

theorem lower_of_onto {X Y : Type} [DecidableEq Y] {s : Op X} {t : Op Y}
    (p : X → Y) (hp : ∀ x y, p (s x y) = t (p x) (p y)) (onto : Function.Surjective p)
    {n : ℕ} (hr : Rank t Set.univ n) (A : Finset X) (hA : Generates s Set.univ A) :
    n ≤ A.card := by
  have hz := image_generates p hp hA
  rw [Set.image_univ, onto.range_eq, ← Finset.coe_image] at hz
  exact (hr.2 _ hz).trans Finset.card_image_le

/-- With the Bose rule, tripling preserves every rank on more than three points. -/
theorem bose_preserves {X : Type} [DecidableEq X] [Fintype X] {s : Op X} (hs : Steiner s)
    (hn : 3 < Fintype.card X) {n : ℕ} (hr : Rank s Set.univ n) :
    Rank (triple s 1) Set.univ n := by
  have u : 3 < (Set.univ : Set X).ncard := by
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card]
  exact bose_rank hs (fun _ _ _ _ => Set.mem_univ _) u hr

private theorem card_vec (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Nat.card V = 3 ^ Module.finrank F V :=
  (Module.natCard_eq_pow_finrank (K := F) (V := V)).trans (by rw [Nat.card_zmod])

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]

abbrev twist (V : Type) [AddCommGroup V] [DecidableEq V] : Op (V × F) :=
  triple affine 1

theorem product_rank (hr : Rank (twist V) Set.univ (Module.finrank F V + 1)) :
    Rank (triple (twist V) 0) Set.univ (Module.finrank F V + 2) := by
  refine ⟨product_le (triple_steiner affine_steiner 1) inferInstance hr, ?_⟩
  let p : (V × F) × F → V × F := fun x => (x.1.1,x.2)
  have hm (x y : (V × F) × F) :
      p (triple (twist V) 0 x y) = affine (p x) (p y) := by
    change (-x.1.1-y.1.1, (if x.1 = y.1 then (0:F) else 0) - x.2 - y.2) =
      (-x.1.1-y.1.1, -x.2-y.2)
    rw [ite_self,zero_sub]
  have sur : Function.Surjective p := fun y => ⟨((y.1,0),y.2),rfl⟩
  have h := affine_rank (V := V × F)
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact lower_of_onto p hm sur h

theorem twist_not_affine (hr : Rank (twist V) Set.univ (Module.finrank F V + 1)) :
    ¬ IsAffine (twist V) := by
  rintro ⟨d,e,he⟩
  have hc : Nat.card (V × F) = Nat.card (Fin d → F) := Nat.card_congr e
  rw [card_vec (V × F),card_vec (Fin d → F),Module.finrank_prod,Module.finrank_self,
    Module.finrank_pi,Fintype.card_fin] at hc
  have hle : Module.finrank F V + 1 ≤ d := by
    by_contra! ht
    exact (Nat.pow_lt_pow_right (by decide : 1 < 3) ht).ne hc.symm
  obtain ⟨A,hA,ha⟩ := hr.1
  have h := lower_of_onto e he e.surjective affine_rank A ha
  rw [Module.finrank_pi,Fintype.card_fin] at h
  omega

/-- For every m ≥ 3 the twist on 3^(m+1) points has rank m+1 and is nondegenerate.
Its direct product with STS(3) has strictly greater rank. -/
theorem counterexamples [Fintype V] (hd : 3 ≤ Module.finrank F V) :
    Steiner (twist V) ∧ Nat.card (V × F) = 3 ^ (Module.finrank F V + 1) ∧
    Nondegenerate (twist V) (Module.finrank F V + 1) ∧ ¬ IsAffine (twist V) ∧
    Steiner (triple (twist V) 0) ∧
    Rank (triple (twist V) 0) Set.univ (Module.finrank F V + 2) := by
  have hn : 3 < Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, card_vec V]
    exact lt_of_lt_of_le (by decide : 3 < 3 ^ 3) (Nat.pow_le_pow_right (by decide) hd)
  have he : Nat.card (V × F) = 3 ^ (Module.finrank F V + 1) := by
    rw [card_vec (V × F),Module.finrank_prod,Module.finrank_self]
  have hs : Steiner (twist V) := triple_steiner affine_steiner 1
  have hr : Rank (twist V) Set.univ (Module.finrank F V + 1) :=
    bose_preserves affine_steiner hn affine_rank
  refine ⟨hs,he,⟨hr,?_⟩,twist_not_affine hr,triple_steiner hs 0,product_rank hr⟩
  intro K hK
  obtain ⟨U,hU,rfl⟩ := bose_max affine_steiner hn hK
  obtain ⟨hu,hcard⟩ := affine_max hd hU
  exact bose_rank affine_steiner hU.1 hcard hu

theorem order_81 :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (s : Op X),
      Steiner s ∧ Nat.card X = 81 ∧ Nondegenerate s 4 ∧ ¬ IsAffine s ∧
      Steiner (triple s 0) ∧ Rank (triple s 0) Set.univ 5 := by
  let V := Fin 3 → F
  have hd : Module.finrank F V = 3 := by rw [Module.finrank_pi,Fintype.card_fin]
  refine ⟨V × F,inferInstance,inferInstance,twist V,?_⟩
  have h := counterexamples (V := V) hd.ge
  rw [hd] at h
  exact h

end TripleBurn

#print axioms TripleBurn.IsAffine
#print axioms TripleBurn.lower_of_onto
#print axioms TripleBurn.bose_preserves
#print axioms TripleBurn.twist
#print axioms TripleBurn.product_rank
#print axioms TripleBurn.twist_not_affine
#print axioms TripleBurn.counterexamples
#print axioms TripleBurn.order_81
