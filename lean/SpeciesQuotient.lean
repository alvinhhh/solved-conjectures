import SpeciesSqueeze
import SpeciesNormalIso
import SpeciesFormula
import Mathlib.Data.Nat.Find

/-!
# Counting actual natural conjugacy classes

Minimize the number of nonisolated indices. Compression proves existence,
and rigidity of a normal diagram identifies the resulting quotient with
the isomorphism types of the incidence species.
-/

namespace NormalDiagram

open DiagramInner Equiv

variable {X : Type}

noncomputable def activeCount (P : Partition X) : ℕ := Nat.card {i // ¬ Inactive P i}

/-- Forgetting at least one new index strictly decreases the measure. -/
theorem active_lt [Finite X] {P Q : Partition X} (h : ∀ i, Inactive P i → Inactive Q i)
    (j : X) (a : ¬ Inactive P j) (b : Inactive Q j) : activeCount Q < activeCount P := by
  classical
  let f : {i // ¬ Inactive Q i} → {i // ¬ Inactive P i} :=
    fun i => ⟨i.val,fun k => i.property (h i.val k)⟩
  let := Fintype.ofFinite {i // ¬ Inactive P i}
  let := Fintype.ofFinite {i // ¬ Inactive Q i}
  rw [activeCount,activeCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · exact fun _ _ e => Subtype.ext (congrArg (fun z : {i // ¬ Inactive P i} => z.val) e)
  · intro t
    obtain ⟨i,hi⟩ := t ⟨j,a⟩
    have eq : i.val = j := congrArg Subtype.val hi
    exact i.property (by rwa [eq])

theorem minimize {M : Type} [Monoid M] (n : M → ℕ) (a : M) :
    ∃ b, Natural a b ∧ ∀ c, Natural b c → n b ≤ n c := by
  classical
  have h : ∃ k, ∃ b, Natural a b ∧ n b = k := ⟨n a,a,Natural.refl a,rfl⟩
  obtain ⟨b,hb,e⟩ := Nat.find_spec h
  refine ⟨b,hb,fun c k => ?_⟩
  rw [e]
  exact Nat.find_min' h ⟨c,hb.trans k,rfl⟩

theorem normal_representative [Finite X] (P : Partition X) :
    ∃ Q, Natural P Q ∧ Normal (rows Q) := by
  obtain ⟨Q,q,minimal⟩ := minimize activeCount P
  refine ⟨Q,q,?_⟩
  by_contra hn
  obtain ⟨A,f,b⟩ := exists_bad hn
  obtain ⟨r,i,ar,ai,ne⟩ := b.large
  let G := squeeze (rows Q) A f r false
  let H := mirror (squeeze (rows Q) A f r true)
  have t : Natural Q (H*Q*G) := natural_iff.mpr ⟨G,H,squeeze_stabilizes b ar,rfl⟩
  apply (not_lt_of_ge (minimal _ t))
  apply active_lt _ i (active_of_large b.large b.conn i ai) (forget_inside Q f r i ai ne.symm)
  intro j hj
  have nj : ¬ A j := fun aj => active_of_large b.large b.conn j aj hj
  exact forget_outside b ar j nj hj

/-- The actual quotient of the whole partition monoid by the four equations. -/
abbrev Classes (X : Type) := Quotient (naturalSetoid (Partition X))

def classOfForm (P : Form X) : Classes X :=
  Quotient.mk _ ((partEquiv X).symm P.val)

theorem form_rows (P : Diagram X) : rows ((partEquiv X).symm P) = P :=
  (partEquiv X).apply_symm_apply P

theorem class_on_forms [Finite X] (P Q : Form X) :
    classOfForm P = classOfForm Q ↔ typeOf P = typeOf Q := by
  rw [classOfForm,classOfForm,Quotient.eq,type_eq_iff]
  change Natural ((partEquiv X).symm P.val) ((partEquiv X).symm Q.val) ↔ _
  rw [normal_iso (by rw [form_rows]; exact P.property) (by rw [form_rows]; exact Q.property),
    form_rows,form_rows]

theorem all_classes [Finite X] : Function.Surjective (classOfForm (X := X)) := by
  rintro ⟨P⟩
  obtain ⟨Q,k,h⟩ := normal_representative P
  refine ⟨⟨rows Q,h⟩,?_⟩
  change Quotient.mk _ ((partEquiv X).symm ((partEquiv X) Q)) = _
  rw [Equiv.symm_apply_apply]
  exact Quotient.sound k.symm

noncomputable section

/-- Identify two quotients through surjections with identical fibres. -/
def identify {A B C : Type} (f : A → B) (g : A → C) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) : B ≃ C where
  toFun b := g (Function.surjInv hf b)
  invFun c := f (Function.surjInv hg c)
  left_inv b := by
    change f _ = b
    exact ((h _ _).mpr (Function.surjInv_eq hg _)).trans (Function.surjInv_eq hf b)
  right_inv c := by
    change g _ = c
    exact ((h _ _).mp (Function.surjInv_eq hf _)).trans (Function.surjInv_eq hg c)

def classEquiv (X : Type) [Finite X] : Classes X ≃ Types X :=
  identify classOfForm typeOf all_classes (type_surjective X) class_on_forms

theorem natural_coefficient (n : ℕ) : Nat.card (Classes (Fin n)) =
    (∑ e : Perm (Fin n), Nat.card {G : Network (Fin n) // fixes e G}) / n.factorial :=
  (Nat.card_congr (classEquiv (Fin n))).trans (coefficient n)

theorem natural_square (n : ℕ) :
    Nat.card (Classes (Fin n)) =
      (∑ s : Perm (Bank (Fin n)),
        Nat.card {M : Set (Bank (Fin n) × Bank (Fin n)) // Mask n s M}) / (2*n).factorial :=
  (Nat.card_congr (classEquiv (Fin n))).trans (square_formula n)

end

end NormalDiagram
