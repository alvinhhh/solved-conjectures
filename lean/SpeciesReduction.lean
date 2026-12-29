import SpeciesPB
import SpeciesQuotient

/-!
# Row restrictions with at most one output on the selected indices

The upper equivalence within A is copied exactly from one row of D.
An optional retained input must be loose on that row. All unused outputs
are singletons. These two choices describe the reductions in PB.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {D : Diagram X} {T : Partition X}
  {A : X → Prop} {c : Bool} {p r : X}

private theorem forbid_third {i j k : X} (h : Hook (rows T) i j false)
    (f : ∀ a b, Hook (rows T) a b false → Fits T (pairBit a b) blank)
    (t : (rows T).r (i,false) (k,true)) : False :=
  (eq_bits.mp t _ _ (f i j h)).mp (Or.inl rfl)

/-- A paired top restriction and separate lower row suffice, provided
that every upper hook can be coloured without colouring a lower end. -/
theorem pairs_shape (d : Pairs D)
    (a : ∀ i j, (rows T).r (i,false) (j,false) → D.r (i,c) (j,c))
    (b : ∀ i j, (rows T).r (i,true) (j,true) → i = j)
    (f : ∀ i j, Hook (rows T) i j false → Fits T (pairBit i j) blank) : Pairs (rows T) := by
  rintro z ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ x y t
  have ij := (rows T).iseqv.trans ((rows T).iseqv.symm x) y
  have ik := (rows T).iseqv.trans ((rows T).iseqv.symm x) t
  have jk := (rows T).iseqv.trans ((rows T).iseqv.symm y) t
  by_cases e : (i,u) = (j,v)
  · exact Or.inl e
  by_cases g : (i,u) = (k,w)
  · exact Or.inr (Or.inl g)
  by_cases l : (j,v) = (k,w)
  · exact Or.inr (Or.inr l)
  exfalso
  cases u <;> cases v <;> cases w
  · have n : (i,c) ≠ (j,c) := fun h => e (congrArg (fun z : X × Bool => (z.1,false)) h)
    have m : (i,c) ≠ (k,c) := fun h => g (congrArg (fun z : X × Bool => (z.1,false)) h)
    have t := d.unique (a i j ij) (a i k ik) n m
    exact l (congrArg (fun z : X × Bool => (z.1,false)) t)
  · exact forbid_third ⟨fun h => e (Prod.ext h rfl),ij⟩ f ik
  · exact forbid_third ⟨fun h => g (Prod.ext h rfl),ik⟩ f ij
  · exact l (Prod.ext (b _ _ jk) rfl)
  · exact forbid_third ⟨fun h => l (Prod.ext h rfl),jk⟩ f ((rows T).iseqv.symm ij)
  · exact g (Prod.ext (b _ _ ik) rfl)
  · exact e (Prod.ext (b _ _ ij) rfl)
  · exact e (Prod.ext (b _ _ ij) rfl)

theorem transfer_pairs (d : Pairs D) (ar : A r) (flag : Prop) (hp : flag → A p ∧ ∀ j, A j → D.r (p,c) (j,c) → p = j)
    (t : ∀ u v, Fits T u v ↔ LocalRow D A c u ∧ (∀ i, ¬ A i → (u i ↔ v i)) ∧
      (flag → (u p ↔ v r))) : Pairs (rows T) := by
  classical
  have top (i j : X) (k : (rows T).r (i,false) (j,false))
      (u : Palette X) (z : LocalRow D A c u) : u i ↔ u j := by
    let v := fun x => if A x then u p else u x
    have h : Fits T u v := (t u v).mpr ⟨z,fun x nx => by simp [v,nx],fun _ => by simp [v,ar]⟩
    exact eq_bits.mp k u v h
  have contained (i j : X) (k : (rows T).r (i,false) (j,false)) : D.r (i,c) (j,c) := by
    let u := fun y => D.r (i,c) (y,c)
    have s : LocalRow D A c u := fun _ _ _ _ e =>
      ⟨fun b => D.iseqv.trans b e,fun b => D.iseqv.trans b (D.iseqv.symm e)⟩
    exact (top i j k u s).mp (D.iseqv.refl _)
  have inside (i j : X) (h : Hook (rows T) i j false) : A i := by
    by_contra n
    have e (a : X) (ha : A a) : ¬ dot i a := fun k => n (k ▸ ha)
    have s : LocalRow D A c (dot i) := fun x y ax ay _ => iff_of_false (e x ax) (e y ay)
    exact h.1 ((top i j h.2 _ s).mp rfl).symm
  apply pairs_shape d contained
  · intro i j k
    let u : Palette X := fun x => if A x then dot i r else dot i x
    have s : LocalRow D A c u := by
      intro x y ax ay _
      simp [u,ax,ay]
    have a : Fits T u (dot i) :=
      (t _ _).mpr ⟨s,fun x nx => by simp [u,nx],fun l => by simp [u,(hp l).1]⟩
    exact ((eq_bits.mp k u _ a).mp rfl).symm
  · intro i j h
    have ai := inside _ _ h
    have aj := inside _ _ h.symm
    have rj := contained _ _ h.2
    have pair (x : X) : pairBit i j x ↔ D.r (i,c) (x,c) := by
      constructor
      · rintro (rfl|rfl)
        · exact D.iseqv.refl _
        · exact rj
      · intro k
        by_cases e : i = x
        · exact Or.inl e
        exact Or.inr (congrArg Prod.fst (d.unique rj k
          (fun s => h.1 (congrArg Prod.fst s)) (fun s => e (congrArg Prod.fst s))))
    apply (t _ _).mpr
    refine ⟨?_,?_,?_⟩
    · intro x y _ _ k
      rw [pair,pair]
      exact ⟨fun l => D.iseqv.trans l k,fun l => D.iseqv.trans l (D.iseqv.symm k)⟩
    · intro x nx
      exact ⟨fun l => nx (l.elim (fun e => e ▸ ai) (fun e => e ▸ aj)),False.elim⟩
    · intro b
      have e := (hp b).2
      constructor
      · rintro (ip|jp)
        · subst i
          exact h.1 (e j aj rj)
        · subst j
          exact h.1 (e i ai (D.iseqv.symm rj)).symm
      · exact False.elim

theorem squeeze_pairs (d : Pairs D) (ar : A r) {f : Bool → X}
    (a : A (f c)) (s : ∀ j, A j → D.r (f c,c) (j,c) → f c = j) : Pairs (rows (squeeze D A f r c)) := by
  apply transfer_pairs (p := f c) (c := c) d ar True (fun _ => ⟨a,s⟩)
  intro u v
  exact ⟨fun t => ⟨t.1,t.2.1,fun _ => t.2.2⟩,
    fun t => ⟨t.1,t.2.1,t.2.2 trivial⟩⟩

theorem mirror_pairs (p : Pairs (rows T)) : Pairs (rows (mirror T)) := by
  let f : X × Bool → X × Bool := fun z => (z.1,!z.2)
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have l : i = j := congrArg Prod.fst h
    have e : (!u) = (!v) := congrArg Prod.snd h
    exact Prod.ext l (by simpa using e)
  intro z
  apply (p (f z)).pull f inj
  rintro ⟨j,v⟩ k
  rcases z with ⟨i,u⟩
  apply eq_bits.mpr
  intro a b h
  have t := eq_bits.mp k b a (show Fits (mirror T) b a from h)
  cases u <;> cases v <;> exact t

end NormalDiagram

/-!
# Locating a local reduction

An offending hook is opposite two singletons or faces a second hook.
Coincident hooks give an isolated pair. Otherwise use three consecutive
indices in the alternating path or cycle.
-/

namespace NormalDiagram

variable {X : Type} {D : Diagram X} {i j k : X} {A : X → Prop} {c : Bool}

structure Hidden (D : Diagram X) (A : X → Prop) : Prop where
  large : Large A
  conn : Connected D A
  closed : ∀ i c, A i → ¬ Exposed D A (i,c)

structure Junction (D : Diagram X) (A : X → Prop) (f : Bool → X) : Prop extends Bad D A f where
  free : ∀ c j, A j → D.r (f c,c) (j,c) → f c = j

private theorem cross_mark {d : Bool} (e : D.r (i,c) (j,d)) (n : c ≠ d) :
    Marked D (i,c) := by
  intro b
  by_cases a : c = b
  · subst b
    exact ⟨i,trivial,D.iseqv.refl _⟩
  · have u : b = d := by cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    subst b
    exact ⟨j,trivial,e⟩

private theorem hook_hidden (p : Pairs D) (h : Hook D i j c) (a : A i) (b : A j) :
    ¬ Exposed D A (i,c) := by
  rintro (m|⟨z,e,n⟩)
  · exact h.1 (marked_loose p m _ h.2)
  · by_cases r : (i,c) = z
    · subst z
      exact n a
    · have t := p.unique h.2 e (fun w => h.1 (congrArg Prod.fst w)) r
      subst z
      exact n b

theorem loose_hidden (h : Loose D i c) (a : A i) (u : ¬ Marked D (i,c)) :
    ¬ Exposed D A (i,c) := by
  rintro (m|⟨⟨j,d⟩,e,n⟩)
  · exact u m
  · by_cases g : c = d
    · subst d
      exact n (show A j from h _ e ▸ a)
    · exact u (cross_mark e g)

private theorem one_junction (p : Pairs D) (h : Hook D i j c)
    (e : i ≠ k) (n : j ≠ k) (a : A i) (b : A j)
    (all : ∀ x, A x → x = i ∨ x = j ∨ x = k) :
    (∀ x, A x → Exposed D A (x,c) → D.r (x,c) (k,c)) ∧
    (∀ x, A x → D.r (k,c) (x,c) → k = x) := by
  constructor
  · intro x ax hx
    rcases all x ax with rfl|rfl|rfl
    · exact (hook_hidden p h a b hx).elim
    · exact (hook_hidden p h.symm b a hx).elim
    · exact D.iseqv.refl _
  · intro x ax hx
    rcases all x ax with rfl|rfl|rfl
    · have t := p.unique h.2 (D.iseqv.symm hx) (fun w => h.1 (congrArg Prod.fst w))
        (fun w => e (congrArg Prod.fst w))
      exact (n (congrArg Prod.fst t)).elim
    · have t := p.unique (D.iseqv.symm h.2) (D.iseqv.symm hx)
        (fun w => h.1.symm (congrArg Prod.fst w)) (fun w => n (congrArg Prod.fst w))
      exact (e (congrArg Prod.fst t)).elim
    · rfl

theorem triple_fork (p : Pairs D) (h : Hook D i j c) (g : Hook D i k (!c)) (e : j ≠ k) :
    Junction D (fun x => x = i ∨ x = j ∨ x = k) (fun b => if b = c then k else j) := by
  let A := fun x => x = i ∨ x = j ∨ x = k
  let f := fun b => if b = c then k else j
  have a : A i := Or.inl rfl
  have b : A j := Or.inr (Or.inl rfl)
  have d : A k := Or.inr (Or.inr rfl)
  have ax (x : X) (hx : A x) : Adj D i x := by
    rcases hx with t|t|t <;> subst x
    · exact ⟨c,D.iseqv.refl _⟩
    · exact ⟨c,h.2⟩
    · exact ⟨!c,g.2⟩
  have h0 : Connected D A := by
    intro U u x y hx hy ux
    obtain ⟨m,t⟩ := ax x hx
    exact u i y a hy (ax y hy) (u x i hx a ⟨m,D.iseqv.symm t⟩ ux)
  have halves (v : Bool) : A (f v) ∧
      (∀ x, A x → Exposed D A (x,v) → D.r (x,v) (f v,v)) ∧
      (∀ x, A x → D.r (f v,v) (x,v) → f v = x) := by
    by_cases t : v = c
    · subst v
      rw [show f c = k by simp [f]]
      exact ⟨d,one_junction p h g.1 e a b (fun _ w => w)⟩
    · have eq : v = !c := by cases v <;> cases c <;> first | contradiction | rfl
      subst v
      rw [show f (!c) = j by simp [f]]
      refine ⟨b,one_junction p g h.1 e.symm a d ?_⟩
      exact fun _ w => w.imp_right Or.symm
  exact ⟨⟨⟨i,j,a,b,h.1⟩,h0,fun v => (halves v).1,fun v => (halves v).2.1⟩,
    fun v => (halves v).2.2⟩

theorem reduction_cases (p : Pairs D) (u : ¬ Reduced D) :
    (∃ A, Hidden D A) ∨ (∃ A f, Junction D A f) := by
  by_cases ht : ∃ A f, Junction D A f
  · exact Or.inr ht
  have alt {i j : X} {c : Bool} (h : Hook D i j c) (n : ¬ Loose D i (!c)) :
      Hook D i j (!c) := by
    refine ⟨h.1,?_⟩
    by_contra t
    apply n
    intro k e
    by_contra g
    exact ht ⟨_,_,triple_fork p h ⟨g,e⟩ (by rintro rfl; exact t e)⟩
  left
  by_contra nh
  apply u
  intro i j c h
  let B := fun x => x = i ∨ x = j
  have a : B i := Or.inl rfl
  have b : B j := Or.inr rfl
  have w (x y : X) (hx : B x) (hy : B y) : Adj D x y := by
    refine ⟨c,?_⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y
    · exact D.iseqv.refl _
    · exact h.2
    · exact D.iseqv.symm h.2
    · exact D.iseqv.refl _
  have req (x : X) (hx : B x) : ¬ Exposed D B (x,c) := by
    rcases hx with t|t <;> subst x
    · exact hook_hidden p h a b
    · exact hook_hidden p h.symm b a
  have cant (v : ∀ x, B x → ¬ Exposed D B (x,!c)) : False := by
    refine nh ⟨B,⟨i,j,a,b,h.1⟩,(fun _ l x y xx yy => l _ _ xx yy (w _ _ xx yy)),?_⟩
    intro x d xx
    by_cases e : d = c
    · subst d
      exact req x xx
    · have t : d = !c := by cases d <;> cases c <;> first | contradiction | rfl
      subst d
      exact v x xx
  have avoid : ¬ Hook D i j (!c) := by
    intro t
    apply cant
    rintro x (s|s) <;> subst x
    · exact hook_hidden p t a b
    · exact hook_hidden p t.symm b a
  have l : Loose D i (!c) := Classical.byContradiction fun n => avoid (alt h n)
  have r : Loose D j (!c) := Classical.byContradiction fun n => avoid (alt h.symm n).symm
  refine ⟨l,?_⟩
  by_contra n
  apply cant
  rintro x (s|s) <;> subst x
  · exact loose_hidden l a (fun m => n (Or.inl m))
  · exact loose_hidden r b (fun m => n (Or.inr m))

end NormalDiagram

/-!
# Discarding an unexposed paired component

On both rows keep all internal pairs of the component, but store no
colour. The factorization therefore retains the bound of two per block
even for two coincident hooks.
-/

namespace NormalDiagram

open DiagramInner InnerCuts

variable {X : Type}

def trim (D : Diagram X) (A : X → Prop) (c : Bool) : Partition X where
  val := ⟨fun u w => LocalRow D A c u ∧ ∀ i, ¬ A i → (u i ↔ w i)⟩
  property := by
    constructor
    · intro u w h
      exact ⟨fun i j ai aj k => not_congr (h.1 i j ai aj k),
        fun i a => not_congr (h.2 i a)⟩
    · intro I u w h
      exact ⟨fun i j ai aj k => exists_congr fun z => (h z).1 i j ai aj k,
        fun i a => exists_congr fun z => (h z).2 i a⟩

variable {P : Partition X} {D : Diagram X} {A : X → Prop} {c : Bool} {r : X}
    {u v w : Palette X}

theorem trim_pairs (p : Pairs D) (ar : A r) (c : Bool) : Pairs (rows (trim D A c)) := by
  apply transfer_pairs (p := r) (c := c) p ar False False.elim
  intro x y
  exact ⟨fun t => ⟨t.1,t.2,False.elim⟩, fun t => ⟨t.1,t.2.1⟩⟩

def Unexposed (D : Diagram X) (A : X → Prop) : Prop := ∀ i c, A i → ¬ Exposed D A (i,c)

private theorem Unexposed.safe_join (b : Unexposed D A)
    (h : Fits (trim D A c) u w) (k : Fits (trim D A (!c)) v w) : Safe D A c v u := by
  refine ⟨h.1,fun i s => ?_⟩
  have n : ¬ A i := fun a => (b i c a) (s.resolve_left (fun g => g a))
  exact (k.2 i n).trans (h.2 i n).symm

private theorem Unexposed.local_join (b : Unexposed D A) (a : LocalRow D A c u) :
    ∃ v, Fits (trim D A c) u v ∧ Fits (trim D A (!c)) v v ∧ Safe D A c u v := by
  let v : Palette X := fun i => ¬ A i ∧ u i
  have out (i : X) (h : ¬ A i) : u i ↔ v i := ⟨fun k => ⟨h,k⟩,And.right⟩
  have flat (d : Bool) : LocalRow D A d v := fun i j ai aj _ =>
    iff_of_false (fun h => h.1 ai) (fun h => h.1 aj)
  refine ⟨v,⟨a,out⟩,⟨flat _,fun _ _ => Iff.rfl⟩,flat _,fun i s => ?_⟩
  exact out i (fun h => b i c h (s.resolve_left (fun g => g h)))

theorem trim_closed (b : Unexposed (rows P) A) :
    unitAt (trim (rows P) A false * mirror (trim (rows P) A true)) P := by
  constructor
  · apply fits_ext
    intro x y
    constructor
    · rintro ⟨v,⟨w,h,k⟩,t⟩
      exact repaint t (b.safe_join h k) (local_fit t true).safe
    · intro t
      obtain ⟨v,h,k,s⟩ := b.local_join (local_fit t false)
      exact ⟨v,⟨v,h,k⟩,repaint t s (local_fit t true).safe⟩
  · apply fits_ext
    intro x y
    constructor
    · rintro ⟨v,t,w,h,k⟩
      exact repaint t (local_fit t false).safe (b.safe_join (c := true) k h)
    · intro t
      obtain ⟨v,h,k,s⟩ := b.local_join (local_fit t true)
      exact ⟨v,repaint t (local_fit t false).safe s,v,k,h⟩

theorem trim_stabilizes (b : Hidden (rows P) A) :
    unitAt (trim (rows P) A false * mirror (trim (rows P) A true)) P :=
  trim_closed b.closed

theorem trim_inside (P : Partition X) (i : X) (hi : A i) :
    Inactive (mirror (trim (rows P) A true) * P * trim (rows P) A false) i := by
  have a (d : Bool) : Fits (trim (rows P) A d) blank (dot i) :=
    ⟨fun _ _ _ _ _ => Iff.rfl,fun j nj => ⟨False.elim,fun t => nj (t.symm ▸ hi)⟩⟩
  exact ⟨⟨blank,⟨blank,a true,fits_blank P⟩,fits_blank _⟩,
    ⟨blank,⟨blank,fits_blank (trim (rows P) A true),fits_blank P⟩,a false⟩⟩

theorem trim_outside (i : X) (ni : ¬ A i) (h : Inactive P i) :
    Inactive (mirror (trim (rows P) A true) * P * trim (rows P) A false) i := by
  have ne (j : X) (a : A j) : ¬ dot i j := fun e => ni (e ▸ a)
  have a (d : Bool) : Fits (trim (rows P) A d) (dot i) (dot i) :=
    ⟨fun j k aj ak _ => iff_of_false (ne j aj) (ne k ak),fun _ _ => Iff.rfl⟩
  exact ⟨⟨blank,⟨dot i,a true,h.1⟩,fits_blank _⟩,
    ⟨dot i,⟨blank,fits_blank (trim (rows P) A true),h.2⟩,a false⟩⟩

end NormalDiagram

/-!
# A normal form theorem for the partial Brauer monoid

The quotient here uses witnesses from the paired submonoid throughout.
-/

namespace NormalDiagram

open DiagramInner InnerCuts Equiv

variable {X : Type} [Finite X] {P Q : PB X}

theorem pb_step {G H : Partition X} (g : Pairs (rows G)) (h : Pairs (rows H))
    (t : unitAt (G*H) P.val) : Natural P ((⟨H,h⟩ : PB X)*P*⟨G,g⟩) :=
  natural_iff.mpr ⟨⟨G,g⟩,⟨H,h⟩,⟨Subtype.ext t.1,Subtype.ext t.2⟩,rfl⟩

theorem reduced_of_minimal (Q : PB X)
    (minimal : ∀ R : PB X, Natural Q R → activeCount Q.val ≤ activeCount R.val) :
    Reduced (rows Q.val) := by
  by_contra hn
  rcases reduction_cases (pb_pairs Q) hn with ⟨A,b⟩ | ⟨A,f,b⟩
  · obtain ⟨r,i,ar,ai,_⟩ := b.large
    have g := trim_pairs (pb_pairs Q) ar false
    have h := mirror_pairs (trim_pairs (pb_pairs Q) ar true)
    apply not_lt_of_ge (minimal _ (pb_step g h (trim_stabilizes b)))
    apply active_lt _ i (active_of_large b.large b.conn i ai) (trim_inside Q.val i ai)
    intro j hj
    exact trim_outside j (fun aj => active_of_large b.large b.conn j aj hj) hj
  · obtain ⟨r,i,ar,ai,ne⟩ := b.large
    have g := squeeze_pairs (pb_pairs Q) ar (f := f) (b.inside false) (b.free false)
    have h := mirror_pairs (squeeze_pairs (pb_pairs Q) ar (f := f) (b.inside true) (b.free true))
    apply not_lt_of_ge (minimal _ (pb_step g h (squeeze_stabilizes b.toBad ar)))
    apply active_lt _ i (active_of_large b.large b.conn i ai) (forget_inside Q.val f r i ai ne.symm)
    intro j hj
    exact forget_outside b.toBad ar j (fun aj => active_of_large b.large b.conn j aj hj) hj

theorem pb_representative (P : PB X) : ∃ Q, Natural P Q ∧ Reduced (rows Q.val) := by
  obtain ⟨Q,q,minimal⟩ := minimize (fun T : PB X => activeCount T.val) P
  exact ⟨Q,q,reduced_of_minimal Q minimal⟩

def SameShape (D E : Diagram X) : Prop :=
  ∃ e : Perm X, ∀ i j c d, E.r (e i,c) (e j,d) ↔ D.r (i,c) (j,d)

theorem pb_iso (p : Reduced (rows P.val)) (q : Reduced (rows Q.val)) :
    Natural P Q ↔ SameShape (rows P.val) (rows Q.val) := by
  constructor
  · intro n
    obtain ⟨g,h,s,a,l,r⟩ := normalize_pair n
    have t := (backwards _ _ _ s).1
    rw [a] at t
    have up : unitAt (g.val*h.val) P.val :=
      ⟨congrArg Subtype.val s.1,congrArg Subtype.val s.2⟩
    have uq : unitAt (h.val*g.val) Q.val :=
      ⟨congrArg Subtype.val t.1,congrArg Subtype.val t.2⟩
    exact sep_matches (G := g.val) (H := h.val)
      (separated_reduced p (pb_pairs (g*h)) up.1 up.2)
      (separated_reduced q (pb_pairs (h*g)) uq.1 uq.2)
      (congrArg Subtype.val l) (congrArg Subtype.val r) up (congrArg Subtype.val a)
  · rintro ⟨e,h⟩
    have k : unitAt (wire e * wire e.symm) P.val := by simp [wire_id,unitAt]
    have t := pb_step (pairs_wire e) (pairs_wire e.symm) (P := P) k
    have a : (⟨wire e.symm,pairs_wire e.symm⟩ : PB X)*P*⟨wire e,pairs_wire e⟩ = Q :=
      Subtype.ext ((wire_mul e).mpr ((matches_iff e).mpr h))
    rwa [a] at t

abbrev ReducedForm (X : Type) [Finite X] := {P : PB X // Reduced (rows P.val)}

def reducedSetoid (X : Type) [Finite X] : Setoid (ReducedForm X) where
  r P Q := SameShape (rows P.val.val) (rows Q.val.val)
  iseqv := by
    constructor
    · exact fun P => (pb_iso P.property P.property).mp (Natural.refl _)
    · exact fun {P Q} h => (pb_iso Q.property P.property).mp
        ((pb_iso P.property Q.property).mpr h).symm
    · exact fun {P Q R} h k => (pb_iso P.property R.property).mp
        (((pb_iso P.property Q.property).mpr h).trans ((pb_iso Q.property R.property).mpr k))

abbrev PBClasses (X : Type) [Finite X] := Quotient (naturalSetoid (PB X))
abbrev ReducedTypes (X : Type) [Finite X] := Quotient (reducedSetoid X)

noncomputable def pbEquiv (X : Type) [Finite X] : PBClasses X ≃ ReducedTypes X := by
  refine identify (fun P : ReducedForm X => Quotient.mk (naturalSetoid (PB X)) P.val)
    (Quotient.mk (reducedSetoid X)) ?_ ?_ ?_
  · rintro ⟨P⟩
    obtain ⟨Q,h,q⟩ := pb_representative P
    exact ⟨⟨Q,q⟩,Quotient.sound h.symm⟩
  · exact fun z => Quotient.exists_rep z
  · intro P Q
    rw [Quotient.eq,Quotient.eq]
    exact pb_iso P.property Q.property

end NormalDiagram
