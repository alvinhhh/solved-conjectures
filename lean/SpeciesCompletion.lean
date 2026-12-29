import SpeciesReduction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Int.Defs
import SpeciesCorrection

/-!
# The Brauer submonoid

A partial pairing is perfect precisely when it preserves the parity of
the number of selected positions in every admissible colouring.
-/

namespace NormalDiagram

open DiagramInner Equiv

variable {X : Type}

def Complete (D : Diagram X) : Prop := ∀ z, ∃ w, z ≠ w ∧ D.r z w

def Perfect (D : Diagram X) : Prop := Pairs D ∧ Complete D

theorem complete_wire (e : Perm X) : Complete (rows (wire e)) := by
  rintro ⟨i,(_|_)⟩
  · exact ⟨(e i,true),by simp,eq_bits.mpr (fun _ _ h => h i)⟩
  · refine ⟨(e.symm i,false),by simp,eq_bits.mpr ?_⟩
    intro x y h
    have k : x (e.symm i) ↔ y (e (e.symm i)) := h _
    rw [e.apply_symm_apply] at k
    exact k.symm

theorem complete_one : Complete (rows (1 : Partition X)) := by
  rintro ⟨i,c⟩
  refine ⟨(i,!c),by simp,eq_bits.mpr ?_⟩
  intro x y h
  change x = y at h
  subst y
  cases c <;> rfl

open scoped Classical in
noncomputable def spin (b : Prop) : ℤ := if b then -1 else 1

theorem spin_square (b : Prop) : spin b * spin b = 1 := by
  by_cases h : b <;> simp [spin,h]

section

variable [Fintype X] {P : Partition X}

noncomputable def massSign (u : Palette X) : ℤ := ∏ i, spin (u i)

def Balanced (P : Partition X) : Prop := ∀ u v, Fits P u v → massSign u = massSign v

theorem sign_square (u : Palette X) : massSign u * massSign u = 1 := by
  unfold massSign
  rw [← Finset.prod_mul_distrib]
  simp [spin_square]

private theorem count_sides (u v : Palette X) :
    (∏ z : X × Bool, spin (side z.2 u v z.1)) = massSign v * massSign u := by
  rw [Fintype.prod_prod_type_right,Fintype.prod_bool]
  rfl

theorem perfect_balanced (p : Perfect (rows P)) : Balanced P := by
  intro u v h
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice p.2
  have w : massSign v * massSign u = 1 := by
    rw [← count_sides]
    refine Finset.prod_ninvolution g ?_ (fun a _ => (hg a).1.symm) (fun _ => Finset.mem_univ _) ?_
    · intro a
      have k := eq_bits.mp (hg a).2 u v h
      rw [propext k,spin_square]
    · intro a
      exact p.1.unique (hg (g a)).2 ((rows P).iseqv.symm (hg a).2)
        (hg (g a)).1 (hg a).1.symm
  calc
    massSign u = 1 * massSign u := (one_mul _).symm
    _ = massSign v * (massSign v * massSign u) := by rw [← mul_assoc,sign_square]
    _ = massSign v := by rw [w,mul_one]

theorem balanced_complete (b : Balanced P) : Complete (rows P) := by
  classical
  intro z
  by_contra n
  let f := fun w : X × Bool => w = z
  let u : Palette X := fun i => f (i,false)
  let v : Palette X := fun i => f (i,true)
  have one (w : X × Bool) (h : (rows P).r z w) : w = z :=
    Classical.byContradiction fun k => n ⟨w,Ne.symm k,h⟩
  have a (w : X × Bool) : side w.2 u v w.1 = f w := by
    rcases w with ⟨i,c⟩
    cases c <;> rfl
  have k : Fits P u v := by
    apply fits_of_bits
    intro i j c d h
    rw [show side c u v i = f (i,c) from a (i,c),
      show side d u v j = f (j,d) from a (j,d)]
    exact ⟨fun e => one _ (show (rows P).r z (j,d) from e ▸ h),
      fun e => one _ (show (rows P).r z (i,c) from e ▸ (rows P).iseqv.symm h)⟩
  have e := count_sides u v
  rw [b _ _ k,sign_square] at e
  have w : (∏ t : X × Bool, spin (side t.2 u v t.1)) = -1 := by
    rw [Finset.prod_eq_single z]
    · rw [a]
      simp [spin,f]
    · intro t _ nt
      rw [a]
      simp [spin,f,nt]
    · simp
  exact (by decide : (-1 : ℤ) ≠ 1) (w.symm.trans e)

end

theorem perfect_mul [Finite X] {P Q : Partition X}
    (p : Perfect (rows P)) (q : Perfect (rows Q)) : Perfect (rows (P*Q)) := by
  let := Fintype.ofFinite X
  refine ⟨pairs_mul p.1 q.1,balanced_complete ?_⟩
  rintro u v ⟨w,h,k⟩
  exact (perfect_balanced p _ _ h).trans (perfect_balanced q _ _ k)

def brauer (X : Type) [Finite X] : Submonoid (Partition X) where
  carrier := {P | Perfect (rows P)}
  one_mem' := ⟨pairs_identity,complete_one⟩
  mul_mem' := perfect_mul

abbrev B (X : Type) [Finite X] := ↥(brauer X)

theorem perfect_B [Finite X] (P : B X) : Perfect (rows P.val) := P.property

end NormalDiagram

/-!
# Retaining a coincident hook pair during contraction

A three-label alternating path can still be contracted in the ordinary
Brauer monoid. A cap joins the two freed labels at each outside row.
In the witness product those caps lie entirely in the middle.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {D : Diagram X} {A : X → Prop} {f : Bool → X}
    {i j k : X} {c d : Bool} {x y : Palette X}

def cap (D : Diagram X) (A : X → Prop) (f : Bool → X) (i j k : X) (c d : Bool) :
    Partition X := squeeze D A f k d * mirror (trim D (twoEnds i j) c)

structure CapSite (D : Diagram X) (A : X → Prop) (f : Bool → X)
    (i j k : X) (c : Bool) : Prop extends Junction D A f where
  hook : Hook D i j c
  ik : i ≠ k
  jk : j ≠ k
  domain : ∀ z, A z ↔ z = i ∨ z = j ∨ z = k
  mates : ∀ d x, A x → x = f d ∨ ∃ y, A y ∧ Hook D x y d

theorem cap_site (p : Pairs D) (a : Hook D i j c) (b : Hook D i k (!c)) (n : j ≠ k) :
    CapSite D (fun x => x = i ∨ x = j ∨ x = k) (fun d => if d = c then k else j) i j k c := by
  refine ⟨triple_fork p a b n,a,b.1,n,fun _ => Iff.rfl,?_⟩
  intro d x hx
  by_cases h : d = c
  · subst d
    rw [ite_eq_left rfl]
    rcases hx with e|e|e <;> subst x
    · exact Or.inr ⟨j,Or.inr (Or.inl rfl),a⟩
    · exact Or.inr ⟨i,Or.inl rfl,a.symm⟩
    · exact Or.inl rfl
  · have t : d = !c := by cases d <;> cases c <;> first | rfl | contradiction
    subst d
    rw [ite_eq_right h]
    rcases hx with e|e|e <;> subst x
    · exact Or.inr ⟨k,Or.inr (Or.inr rfl),b⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,Or.inl rfl,b.symm⟩

variable (b : CapSite D A f i j k c)
include b

theorem CapSite.keep : A k := (b.domain k).mpr (Or.inr (Or.inr rfl))

theorem CapSite.first : A i := (b.domain i).mpr (Or.inl rfl)

theorem CapSite.second : A j := (b.domain j).mpr (Or.inr (Or.inl rfl))

theorem cap_fit :
    Fits (cap D A f i j k c d) x y ↔ Fits (squeeze D A f k d) x y ∧ (y i ↔ y j) := by
  constructor
  · rintro ⟨v,a,h⟩
    have nk : ¬ twoEnds i j k := fun e => e.elim b.ik.symm b.jk.symm
    refine ⟨⟨a.1,?_,a.2.2.trans (h.2 k nk).symm⟩,h.1 i j (Or.inl rfl) (Or.inr rfl) b.hook.2⟩
    intro z nz
    have e : ¬ twoEnds i j z := fun t =>
      t.elim (fun u => nz (u.symm ▸ b.first)) (fun u => nz (u.symm ▸ b.second))
    exact (a.2.1 z nz).trans (h.2 z e).symm
  · rintro ⟨a,h⟩
    refine ⟨y,a,?_,fun _ _ => Iff.rfl⟩
    rintro z t (e|e) (l|l) _ <;> subst z <;> subst t
    · rfl
    · exact h
    · exact h.symm
    · rfl

theorem cap_perfect [Finite X] (p : Pairs D) (d : Bool) :
    Perfect (rows (cap D A f i j k c d)) := by
  have ai : twoEnds i j i := Or.inl rfl
  refine ⟨pairs_mul (squeeze_pairs p b.keep (f := f) (b.inside d) (b.free d))
    (mirror_pairs (trim_pairs p ai c)),?_⟩
  have sent : (rows (cap D A f i j k c d)).r (f d,false) (k,true) :=
    eq_bits.mpr (fun _ _ h => ((cap_fit b).mp h).1.2.2)
  have arc : (rows (cap D A f i j k c d)).r (i,true) (j,true) :=
    eq_bits.mpr (fun _ _ h => ((cap_fit b).mp h).2)
  have vert (z : X) (nz : ¬ A z) : (rows (cap D A f i j k c d)).r (z,false) (z,true) :=
    eq_bits.mpr (fun _ _ h => ((cap_fit b).mp h).1.2.1 z nz)
  rintro ⟨z,(_|_)⟩
  · by_cases az : A z
    · rcases b.mates d z az with e | ⟨t,at',g⟩
      · subst z
        exact ⟨(k,true),by simp,sent⟩
      · exact ⟨(t,false),fun l => g.1 (congrArg Prod.fst l),
          eq_bits.mpr (fun _ _ h => ((cap_fit b).mp h).1.1 z t az at' g.2)⟩
    · exact ⟨(z,true),by simp,vert z az⟩
  · by_cases az : A z
    · rcases (b.domain z).mp az with e|e|e <;> subst z
      · exact ⟨(j,true),fun l => b.hook.1 (congrArg Prod.fst l),arc⟩
      · exact ⟨(i,true),fun l => b.hook.1.symm (congrArg Prod.fst l),
          (rows _).iseqv.symm arc⟩
      · exact ⟨(f d,false),by simp,(rows _).iseqv.symm sent⟩
    · exact ⟨(z,false),by simp,(rows _).iseqv.symm (vert z az)⟩

theorem cap_cancel :
    cap D A f i j k c false * mirror (cap D A f i j k c true) =
    squeeze D A f k false * mirror (squeeze D A f k true) := by
  apply fits_ext
  intro u v
  constructor
  · rintro ⟨w,a,h⟩
    exact ⟨w,((cap_fit b).mp a).1,((cap_fit b).mp h).1⟩
  · rintro ⟨w,a,h⟩
    let z := fun t => ¬ twoEnds i j t ∧ w t
    have eq : z i ↔ z j := iff_of_false (fun t => t.1 (Or.inl rfl)) (fun t => t.1 (Or.inr rfl))
    have nk : ¬ twoEnds i j k := fun e => e.elim b.ik.symm b.jk.symm
    have t (d : Bool) (r : Palette X) (l : Fits (squeeze D A f k d) r w) :
        Fits (cap D A f i j k c d) r z := by
      refine (cap_fit b).mpr ⟨⟨l.1,?_,l.2.2.trans ⟨fun u => ⟨nk,u⟩,And.right⟩⟩,eq⟩
      intro x nx
      have ne : ¬ twoEnds i j x := fun e =>
        e.elim (fun u => nx (u.symm ▸ b.first)) (fun u => nx (u.symm ▸ b.second))
      exact (l.2.1 x nx).trans ⟨fun y => ⟨ne,y⟩,And.right⟩
    exact ⟨z,t false u a,t true v h⟩

end NormalDiagram

/-!
# Reaching an ordinary Brauer normal form

At each step two additional indices belong to a pair of coincident
hooks. Such indices are left unchanged by every later contraction.
-/

namespace NormalDiagram

open DiagramInner InnerCuts

variable {X : Type} {D : Diagram X} {i j k : X} {c : Bool}

def Aligned (D : Diagram X) (i : X) : Prop := ∃ j, ∀ c, Hook D i j c

def Ordinary (D : Diagram X) : Prop :=
  ∀ i j c, Hook D i j c → Hook D i j (!c) ∨ Marked D (i,!c)

theorem Hook.unique (a : Hook D i j c) (p : Pairs D) (b : Hook D i k c) : j = k :=
  congrArg Prod.fst (p.unique a.2 b.2 (fun h => a.1 (congrArg Prod.fst h))
    (fun h => b.1 (congrArg Prod.fst h)))

theorem Hook.align (a : Hook D i j c) (p : Pairs D) (e : Aligned D i) :
    ∀ t, Hook D i j t := by
  obtain ⟨l,h⟩ := e
  have k := a.unique p (h c)
  rwa [k]

theorem Hook.aligned_iff (a : Hook D i j c) (p : Pairs D) :
    Aligned D i ↔ Aligned D j :=
  ⟨fun h => ⟨i,fun b => (a.align p h b).symm⟩,
    fun h => ⟨j,fun b => (a.symm.align p h b).symm⟩⟩

theorem mate_or_mark (a : Complete D) (i : X) (c : Bool) :
    (∃ j, Hook D i j c) ∨ Marked D (i,c) := by
  obtain ⟨⟨j,d⟩,n,h⟩ := a (i,c)
  by_cases e : c = d
  · subst d
    exact Or.inl ⟨j,fun k => n (Prod.ext k rfl),h⟩
  right
  intro b
  by_cases t : c = b
  · subst b
    exact ⟨i,trivial,D.iseqv.refl _⟩
  · have u : b = d := by cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    subst b
    exact ⟨j,trivial,h⟩

theorem no_alignment (p : Pairs D) (a : Hook D i j c) (b : Hook D i k (!c)) (n : j ≠ k) :
    ¬ Aligned D i := fun h => n ((a.align p h (!c)).unique p b)

variable [Finite X]

theorem perfect_mirror {T : Partition X} (t : Perfect (rows T)) :
    Perfect (rows (mirror T)) := by
  let := Fintype.ofFinite X
  exact ⟨mirror_pairs t.1,balanced_complete (fun u v h => (perfect_balanced t v u h).symm)⟩

noncomputable def remaining (T : B X) : ℕ := Nat.card {z // ¬ Aligned (rows T.val) z}

theorem more_aligned {P Q : B X} (add : ∀ z, Aligned (rows P.val) z → Aligned (rows Q.val) z)
    (z : X) (a : ¬ Aligned (rows P.val) z) (b : Aligned (rows Q.val) z) : remaining Q < remaining P := by
  classical
  let f : {i // ¬ Aligned (rows Q.val) i} → {i // ¬ Aligned (rows P.val) i} :=
    fun i => ⟨i.val,fun k => i.property (add i.val k)⟩
  let := Fintype.ofFinite {i // ¬ Aligned (rows P.val) i}
  let := Fintype.ofFinite {i // ¬ Aligned (rows Q.val) i}
  rw [remaining,remaining,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · exact fun _ _ e => Subtype.ext
      (congrArg (fun t : {i // ¬ Aligned (rows P.val) i} => t.val) e)
  · intro t
    obtain ⟨i,hi⟩ := t ⟨z,a⟩
    have eq : i.val = z := congrArg Subtype.val hi
    exact i.property (by rwa [eq])

theorem cap_progress (P : B X) (a : Hook (rows P.val) i j c)
    (b : Hook (rows P.val) i k (!c)) (n : j ≠ k) :
    ∃ Q, Natural P Q ∧ remaining Q < remaining P := by
  let D := rows P.val
  let A := fun x => x = i ∨ x = j ∨ x = k
  let f := fun d => if d = c then k else j
  have p : Pairs D := (perfect_B P).1
  have site : CapSite D A f i j k c := cap_site p a b n
  let C := cap D A f i j k c
  let G : B X := ⟨C false,cap_perfect site p false⟩
  let H : B X := ⟨mirror (C true),perfect_mirror (cap_perfect site p true)⟩
  have s : unitAt (C false * mirror (C true)) P.val := by
    unfold C
    rw [cap_cancel site]
    exact squeeze_stabilizes site.toBad site.keep
  let Q := H*P*G
  have na : ¬ Aligned D i := no_alignment p a b n
  have out (z : X) (h : Aligned D z) : ¬ A z := by
    rintro (e|e|e) <;> subst z
    · exact na h
    · exact na ((a.aligned_iff p).mpr h)
    · exact na ((b.aligned_iff p).mpr h)
  have new : Aligned (rows Q.val) i := by
    refine ⟨j,fun d => ⟨a.1,eq_bits.mpr ?_⟩⟩
    rintro x y ⟨t,⟨u,v,_⟩,w⟩
    cases d
    · exact ((cap_fit site (d := true)).mp v).2
    · exact ((cap_fit site (d := false)).mp w).2
  refine ⟨Q,natural_iff.mpr ⟨G,H,⟨Subtype.ext s.1,Subtype.ext s.2⟩,rfl⟩,
    more_aligned ?_ i na new⟩
  rintro z ⟨l,h⟩
  have nz := out z ⟨l,h⟩
  have nl := out l ⟨z,fun d => (h d).symm⟩
  refine ⟨l,fun d => ⟨(h d).1,eq_bits.mpr ?_⟩⟩
  rintro x y ⟨t,⟨u,v,g⟩,w⟩
  have up : Fits (C true) u x := v
  have dn : Fits (C false) t y := w
  have top := ((cap_fit site (d := true)).mp up).1.2.1
  have bot := ((cap_fit site (d := false)).mp dn).1.2.1
  cases d
  · exact (top z nz).symm.trans ((eq_bits.mp (h false).2 u t g).trans (top l nl))
  · exact (bot z nz).symm.trans ((eq_bits.mp (h true).2 u t g).trans (bot l nl))

theorem ordinary_representative (P : B X) : ∃ Q, Natural P Q ∧ Ordinary (rows Q.val) := by
  obtain ⟨Q,q,minimal⟩ := minimize remaining P
  refine ⟨Q,q,?_⟩
  intro i j c a
  rcases mate_or_mark (perfect_B Q).2 i (!c) with ⟨k,b⟩ | h
  · by_cases e : j = k
    · subst k
      exact Or.inl b
    · obtain ⟨R,t,u⟩ := cap_progress Q a b e
      exact (not_lt_of_ge (minimal R t) u).elim
  · exact Or.inr h

end NormalDiagram
