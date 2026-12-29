import SpeciesCompletion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

/-!
# Restoring a pairing on the blank labels

On the indices reserved for aligned hooks, the two rows carry one
fixed-point-free involution. Such involutions on equally large finite
sets are intertwined by a bijection.
-/

namespace NormalDiagram

variable {X Y : Type}

private theorem split_mates [Finite X] (f : X → X)
    (t : Function.Involutive f) (n : ∀ x, x ≠ f x) :
    ∃ H : X → Prop, ∃ e : ({x // H x} × Bool) ≃ X,
      ∀ i c, e (i,!c) = f (e (i,c)) := by
  let := Fintype.ofFinite X
  let a := Fintype.equivFin X
  let H := fun x => a x < a (f x)
  let b : {x // H x} × Bool → X := fun u => if u.2 then f u.1.val else u.1.val
  have lt (x : X) (h : ¬ H x) : H (f x) := by
    change a (f x) < a (f (f x))
    rw [t x]
    exact lt_of_le_of_ne (le_of_not_gt h) (fun k => n x (a.injective k.symm))
  have nt (x : X) (h : H x) : ¬ H (f x) := by
    change ¬ a (f x) < a (f (f x))
    rw [t x]
    exact not_lt_of_ge (le_of_lt h)
  have surj : Function.Surjective b := by
    intro x
    by_cases h : H x
    · exact ⟨(⟨x,h⟩,false),rfl⟩
    · exact ⟨(⟨f x,lt x h⟩,true),t x⟩
  have inj : Function.Injective b := by
    rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ h
    · exact Prod.ext (Subtype.ext h) rfl
    · change i.val = f j.val at h
      exact (nt j.val j.property (h ▸ i.property)).elim
    · change f i.val = j.val at h
      exact (nt i.val i.property (h.symm ▸ j.property)).elim
    · exact Prod.ext (Subtype.ext (t.injective h)) rfl
  refine ⟨H,Equiv.ofBijective b ⟨inj,surj⟩,?_⟩
  rintro i (_|_)
  · rfl
  · exact (t i.val).symm

theorem intertwine [Finite X] [Finite Y] (a : X ≃ Y) (f : X → X) (g : Y → Y)
    (t : Function.Involutive f) (u : Function.Involutive g)
    (m : ∀ x, x ≠ f x) (n : ∀ y, y ≠ g y) :
    ∃ b : X ≃ Y, ∀ x, b (f x) = g (b x) := by
  obtain ⟨H,e,l⟩ := split_mates f t m
  obtain ⟨K,d,r⟩ := split_mates g u n
  let := Fintype.ofFinite {x // H x}
  let := Fintype.ofFinite {y // K y}
  have k := Fintype.card_congr ((e.trans a).trans d.symm)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at k
  let h : {x // H x} ≃ {y // K y} := Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) k)
  let b := (e.symm.trans (Equiv.prodCongr h (Equiv.refl Bool))).trans d
  have rb (i : {x // H x}) (c : Bool) : b (e (i,c)) = d (h i,c) := by simp [b]
  refine ⟨b,?_⟩
  intro x
  obtain ⟨⟨i,c⟩,rfl⟩ := e.surjective x
  rw [← l,rb,rb,r]

abbrev Reserved (D : Diagram X) := {i // Aligned D i}

variable {D E : Diagram X}

noncomputable def partner (D : Diagram X) (i : Reserved D) : Reserved D :=
  ⟨i.property.choose,i.val,fun c => (i.property.choose_spec c).symm⟩

theorem partner_hook (i : Reserved D) (c : Bool) : Hook D i.val (partner D i).val c :=
  i.property.choose_spec c

theorem partner_fixed_free (i : Reserved D) : i ≠ partner D i :=
  fun h => (partner_hook i false).1 (congrArg Subtype.val h)

theorem partner_inv (p : Pairs D) : Function.Involutive (partner D) := by
  intro i
  exact Subtype.ext ((partner_hook (partner D i) false).unique p (partner_hook i false).symm)

theorem restore_pairs [Finite X] (p : Pairs D) (q : Pairs E)
    (a : Equiv.Perm X) (s : ∀ i, Aligned D i ↔ Aligned E (a i)) :
    ∃ b : Equiv.Perm X, (∀ i, ¬ Aligned D i → b i = a i) ∧
      (∀ i, Aligned D i → Aligned E (b i)) ∧
      (∀ i j c, Aligned D i → Hook D i j c → Hook E (b i) (b j) c) := by
  classical
  let z : Reserved D ≃ Reserved E := Equiv.subtypeEquiv a s
  obtain ⟨h,k⟩ := intertwine z _ _ (partner_inv p) (partner_inv q)
    partner_fixed_free partner_fixed_free
  let t : {i // ¬ Aligned D i} ≃ {i // ¬ Aligned E i} :=
    Equiv.subtypeEquiv a (fun i => not_congr (s i))
  let b := ((Equiv.sumCompl (Aligned D)).symm.trans
    (Equiv.sumCongr h t)).trans (Equiv.sumCompl (Aligned E))
  have inb (i : Reserved D) : b i.val = (h i).val := by
    simp only [b,Equiv.trans_apply,Equiv.sumCompl_symm_apply_pos,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
  refine ⟨b,?_,?_,?_⟩
  · intro i hi
    simp only [b,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    rfl
  · intro i hi
    rw [show b i = _ from inb ⟨i,hi⟩]
    exact (h ⟨i,hi⟩).property
  · intro i j c hi g
    let x : Reserved D := ⟨i,hi⟩
    have eq := g.unique p (partner_hook x c)
    change Hook E (b x.val) (b j) c
    rw [eq,inb,inb,k]
    exact partner_hook _ _

end NormalDiagram

/-!
# Replacing coincident hooks by isolated singletons

The freed indices are recognizable from the resulting plain diagram.
All other incidences are unchanged.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {D : Diagram X} {P : Partition X}
    {i j : X} {c d : Bool}

theorem aligned_link (p : Pairs D) (a : Aligned D i) (k : D.r (i,c) (j,d)) :
    c = d ∧ Aligned D j := by
  by_cases e : (i,c) = (j,d)
  · cases e
    exact ⟨rfl,a⟩
  obtain ⟨l,h⟩ := a
  have w := p.unique (h c).2 k (fun z => (h c).1 (congrArg Prod.fst z)) e
  cases w
  exact ⟨rfl,⟨i,fun t => (h t).symm⟩⟩

theorem aligned_closed (p : Pairs D) : Unexposed D (Aligned D) := by
  intro x b a
  rintro (m|⟨⟨y,t⟩,r,n⟩)
  · obtain ⟨j,_,k⟩ := m (!b)
    have e : b = !b := (aligned_link p a k).1
    simp at e
  · exact n (aligned_link p a r).2

theorem trim_any (p : Pairs D) (A : X → Prop) (c : Bool) :
    Pairs (rows (trim D A c)) := by
  by_cases a : ∃ x, A x
  · obtain ⟨x,h⟩ := a
    exact trim_pairs p h c
  have h (i : X) : ¬ A i := fun k => a ⟨i,k⟩
  have w : trim D A c = 1 := by
    apply fits_ext
    intro u v
    constructor
    · exact fun k => funext fun i => propext (k.2 i (h i))
    · intro e
      change u = v at e
      subst v
      exact ⟨fun i _ t => (h i t).elim,fun _ _ => Iff.rfl⟩
  rw [w]
  exact pairs_identity

def strip (T : Partition X) : Partition X :=
  mirror (trim (rows T) (Aligned (rows T)) true) * T *
    trim (rows T) (Aligned (rows T)) false

theorem inactive_eq (s : Inactive P i) (h : (rows P).r (i,c) (j,d)) : (i,c) = (j,d) := by
  cases c <;> cases d
  · exact Prod.ext ((eq_bits.mp h _ _ s.1).mp rfl).symm rfl
  · exact False.elim ((eq_bits.mp h _ _ s.1).mp rfl)
  · exact False.elim ((eq_bits.mp h _ _ s.2).mp rfl)
  · exact Prod.ext ((eq_bits.mp h _ _ s.2).mp rfl).symm rfl

def Vacant (D : Diagram X) (i : X) : Prop :=
  ∀ c j d, D.r (i,c) (j,d) → (i,c) = (j,d)

private theorem aligned_fit (p : Pairs (rows P)) {u v : Palette X}
    (h : Fits P u v) (c d : Bool) :
    LocalRow (rows P) (Aligned (rows P)) c (side d u v) := by
  intro i j a _ l
  by_cases e : i = j
  · subst j
    exact Iff.rfl
  have k : Hook (rows P) i j c := ⟨e,l⟩
  exact eq_bits.mp (k.align p a d).2 _ _ h

theorem strip_link (p : Pairs (rows P)) :
    (rows (strip P)).r (i,c) (j,d) ↔ (i,c) = (j,d) ∨
      (¬ Aligned (rows P) i ∧ ¬ Aligned (rows P) j ∧ (rows P).r (i,c) (j,d)) := by
  constructor
  · intro h
    by_cases e : (i,c) = (j,d)
    · exact Or.inl e
    right
    refine ⟨fun a => e (inactive_eq (trim_inside P i a) h),
      fun a => e (inactive_eq (trim_inside P j a) ((rows (strip P)).iseqv.symm h)).symm,
      eq_bits.mpr ?_⟩
    intro u v t
    have k : Fits (strip P) u v :=
      ⟨v,⟨u,⟨aligned_fit p t true false,fun _ _ => Iff.rfl⟩,t⟩,
        aligned_fit p t false true,fun _ _ => Iff.rfl⟩
    exact eq_bits.mp h _ _ k
  · rintro (e|⟨a,b,h⟩)
    · cases e
      exact (rows _).iseqv.refl _
    · apply eq_bits.mpr
      rintro x y ⟨v,⟨u,l,t⟩,r⟩
      have move (z : X) (w : Bool) (n : ¬ Aligned (rows P) z) :
          side w u v z ↔ side w x y z := by
        cases w
        · exact l.2 z n
        · exact r.2 z n
      exact (move i c a).symm.trans ((eq_bits.mp h u v t).trans (move j d b))

theorem strip_vacant (p : Perfect (rows P)) (x : X) :
    Vacant (rows (strip P)) x ↔ Aligned (rows P) x := by
  constructor
  · intro t
    by_contra n
    obtain ⟨⟨y,b⟩,e,k⟩ := p.2 (x,false)
    have u : ¬ Aligned (rows P) y :=
      fun a => n (aligned_link p.1 a ((rows P).iseqv.symm k)).2
    exact e (t false y b ((strip_link p.1).mpr (Or.inr ⟨n,u,k⟩)))
  · intro a u y v t
    exact ((strip_link p.1).mp t).elim id (fun k => (k.1 a).elim)

theorem strip_plain (p : Pairs (rows P)) (b : Ordinary (rows P)) :
    Printed (rows (strip P)) := by
  intro x y u t
  have k := ((strip_link p).mp t.2).resolve_left (fun e => t.1 (congrArg Prod.fst e))
  have a : Hook (rows P) x y u := ⟨t.1,k.2.2⟩
  rcases b x y u a with h|m
  · apply (k.1 _).elim
    refine ⟨y,fun v => ?_⟩
    by_cases e : v = u
    · rwa [e]
    · have w : v = !u := by cases v <;> cases u <;> first | rfl | contradiction
      rwa [w]
  · intro v
    obtain ⟨z,_,l⟩ := m v
    have n : ¬ Aligned (rows P) z :=
      fun w => k.1 (aligned_link p w ((rows P).iseqv.symm l)).2
    exact ⟨z,trivial,(strip_link p).mpr (Or.inr ⟨k.1,n,l⟩)⟩

variable [Finite X]

def asPartial (T : B X) : PB X := ⟨T.val,(perfect_B T).1⟩

def stripped (T : B X) : PB X := ⟨strip T.val,
  pairs_mul (pairs_mul (mirror_pairs (trim_any (perfect_B T).1 _ true)) (perfect_B T).1)
    (trim_any (perfect_B T).1 _ false)⟩

theorem strip_conjugate (T : B X) : Natural (asPartial T) (stripped T) :=
  pb_step (P := asPartial T) (trim_any (perfect_B T).1 _ false)
    (mirror_pairs (trim_any (perfect_B T).1 _ true))
    (trim_closed (aligned_closed (perfect_B T).1))

end NormalDiagram

/-!
# Ordinary Brauer conjugacy

Strip the aligned pairs in the partial Brauer monoid. Ordinary normal
forms then give plain partial matchings. Restore any pairing on their
vacant positions by an independent permutation there.
-/

namespace NormalDiagram

open DiagramInner InnerCuts Equiv

variable {X : Type} {D E : Diagram X} {P Q : Partition X} {a : Perm X}

private theorem unlabel_pair {i j : X} {c d : Bool} (a : Perm X)
    (k : (a i,c) = (a j,d)) : (i,c) = (j,d) := by
  have e := congrArg Prod.snd k
  exact Prod.ext (a.injective (congrArg Prod.fst k)) e

theorem vacant_shape
    (h : ∀ i j c d, E.r (a i,c) (a j,d) ↔ D.r (i,c) (j,d)) (i : X) :
    Vacant D i ↔ Vacant E (a i) := by
  constructor
  · intro s c y d t
    obtain ⟨j,rfl⟩ := a.surjective y
    have k := s c j d ((h i j c d).mp t)
    cases k
    rfl
  · intro s c j d t
    have k := s c (a j) d ((h i j c d).mpr t)
    exact unlabel_pair a k

theorem perfect_shape (p : Complete D) (q : Pairs E)
    (h : ∀ i j c d, D.r (i,c) (j,d) → E.r (a i,c) (a j,d)) :
    SameShape D E := by
  refine ⟨a,fun i j c d => ⟨?_,h i j c d⟩⟩
  intro k
  by_cases b : (i,c) = (j,d)
  · cases b
    exact D.iseqv.refl _
  obtain ⟨⟨z,t⟩,n,l⟩ := p (i,c)
  have e := q.unique k (h _ _ _ _ l)
    (fun m => b (unlabel_pair a m))
    (fun m => n (unlabel_pair a m))
  have w : (j,d) = (z,t) := unlabel_pair a e
  rwa [w]

theorem restore_shape [Finite X] (p : Perfect (rows P)) (q : Perfect (rows Q))
    (h : SameShape (rows (strip P)) (rows (strip Q))) : SameShape (rows P) (rows Q) := by
  obtain ⟨e,k⟩ := h
  have act (i : X) : Aligned (rows P) i ↔ Aligned (rows Q) (e i) :=
    (strip_vacant p i).symm.trans ((vacant_shape k i).trans (strip_vacant q _))
  obtain ⟨b,out,_,link⟩ := restore_pairs p.1 q.1 e act
  apply perfect_shape (a := b) p.2 q.1
  intro i j c d w
  by_cases t : Aligned (rows P) i
  · have z := (aligned_link p.1 t w).1
    subst d
    by_cases n : i = j
    · subst j
      exact (rows _).iseqv.refl _
    · exact (link i j c t ⟨n,w⟩).2
  · have nj : ¬ Aligned (rows P) j :=
      fun g => t (aligned_link p.1 g ((rows P).iseqv.symm w)).2
    rw [out i t,out j nj]
    have r := (k i j c d).mpr ((strip_link p.1).mpr (Or.inr ⟨t,nj,w⟩))
    rcases (strip_link q.1).mp r with m|m
    · rw [m]
    · exact m.2.2

variable [Finite X]

theorem natural_partial {S T : B X} (h : Natural S T) : Natural (asPartial S) (asPartial T) := by
  obtain ⟨g,k,r,s,v,w⟩ := h
  let u : B X → PB X := asPartial
  exact ⟨u g,u k,congrArg u r,congrArg u s,congrArg u v,congrArg u w⟩

theorem ordinary_iso {S T : B X} (p : Ordinary (rows S.val)) (q : Ordinary (rows T.val)) :
    Natural S T ↔ SameShape (rows S.val) (rows T.val) := by
  constructor
  · intro h
    have a : Printed (rows (stripped S).val) := strip_plain (perfect_B S).1 p
    have b : Printed (rows (stripped T).val) := strip_plain (perfect_B T).1 q
    have t := (strip_conjugate S).symm.trans ((natural_partial h).trans (strip_conjugate T))
    exact restore_shape (perfect_B S) (perfect_B T)
      ((pb_iso (printed_reduced (pb_pairs _) a) (printed_reduced (pb_pairs _) b)).mp t)
  · rintro ⟨e,h⟩
    have t : unitAt (wire e * wire e.symm) S.val := by simp [wire_id,unitAt]
    exact natural_iff.mpr
      ⟨⟨wire e,pairs_wire e,complete_wire e⟩,⟨wire e.symm,pairs_wire e.symm,complete_wire e.symm⟩,
        ⟨Subtype.ext t.1,Subtype.ext t.2⟩,Subtype.ext ((wire_mul e).mpr ((matches_iff e).mpr h))⟩

abbrev BrauerForm (X : Type) [Finite X] := {P : B X // Ordinary (rows P.val)}

def ordinarySetoid (X : Type) [Finite X] : Setoid (BrauerForm X) where
  r P Q := SameShape (rows P.val.val) (rows Q.val.val)
  iseqv := by
    constructor
    · exact fun P => (ordinary_iso P.property P.property).mp (Natural.refl _)
    · exact fun {P Q} h => (ordinary_iso Q.property P.property).mp
        ((ordinary_iso P.property Q.property).mpr h).symm
    · exact fun {P Q R} h k => (ordinary_iso P.property R.property).mp
        (((ordinary_iso P.property Q.property).mpr h).trans ((ordinary_iso Q.property R.property).mpr k))

abbrev BClasses (X : Type) [Finite X] := Quotient (naturalSetoid (B X))
abbrev OrdinaryTypes (X : Type) [Finite X] := Quotient (ordinarySetoid X)

noncomputable def brauerEquiv (X : Type) [Finite X] : BClasses X ≃ OrdinaryTypes X := by
  refine identify (fun P : BrauerForm X => Quotient.mk (naturalSetoid (B X)) P.val)
    (Quotient.mk (ordinarySetoid X)) ?_ ?_ ?_
  · rintro ⟨P⟩
    obtain ⟨Q,h,q⟩ := ordinary_representative P
    exact ⟨⟨Q,q⟩,Quotient.sound h.symm⟩
  · exact fun z => Quotient.exists_rep z
  · intro P Q
    rw [Quotient.eq,Quotient.eq]
    exact ordinary_iso P.property Q.property

end NormalDiagram
