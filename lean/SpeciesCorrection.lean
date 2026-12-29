import SpeciesReduction

/-!
# Plain paired diagrams

Plain is the printed condition in Definition 5.12. It characterizes
ambient partition normality on paired diagrams. The extra internal
obstructions are precisely the hooks allowed in Reduced but not Printed.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {D : Diagram X} {A : X → Prop} {f : Bool → X}

theorem Bad.not_normal (b : Bad D A f) : ¬ Normal D := by
  intro h
  obtain ⟨c,i,j,ai,aj,ei,ej,n⟩ := (exposed_normal D).mp h A b.large b.conn
  exact n (D.iseqv.trans (b.cover c i ai ei) (D.iseqv.symm (b.cover c j aj ej)))

theorem normal_reduced (p : Pairs D) (m : Normal D) : Reduced D := by
  by_contra n
  rcases reduction_cases p n with ⟨B,b⟩ | ⟨B,g,b⟩
  · obtain ⟨c,i,_,ai,_,e,_,_⟩ := (exposed_normal D).mp m B b.large b.conn
    exact b.closed i c ai e
  · exact b.toBad.not_normal m

def twoEnds (i j x : X) : Prop := x = i ∨ x = j

theorem hook_bad {i j : X} {c : Bool} (r : Reduced D) (h : Hook D i j c)
    (u : ¬ Marked D (i,!c)) : Bad D (twoEnds i j) (fun _ => j) := by
  have ai : twoEnds i j i := Or.inl rfl
  have aj : twoEnds i j j := Or.inr rfl
  have e (x : X) (a : twoEnds i j x) : D.r (x,c) (j,c) := by
    rcases a with t|t <;> subst x
    · exact h.2
    · exact D.iseqv.refl _
  refine ⟨⟨i,j,ai,aj,h.1⟩,?_,fun _ => aj,?_⟩
  · intro U s x y ax ay
    exact s x y ax ay ⟨c,D.iseqv.trans (e x ax) (D.iseqv.symm (e y ay))⟩
  · intro d x ax k
    by_cases t : d = c
    · subst d
      exact e x ax
    · have v : d = !c := by cases d <;> cases c <;> first | rfl | contradiction
      subst d
      rcases ax with l|l <;> subst x
      · exact (loose_hidden (r i j c h).1 ai u k).elim
      · exact D.iseqv.refl _

theorem paired_normal (p : Pairs D) : Normal D ↔ Printed D := by
  constructor
  · intro m i j c h
    exact Classical.byContradiction fun n => (hook_bad (normal_reduced p m) h n).not_normal m
  · intro h
    rw [exposed_normal]
    intro B l b
    obtain ⟨i,j,ai,aj,n⟩ := l
    by_contra no
    apply n
    apply b (fun x => i = x) _ i j ai aj rfl
    rintro x y ax ay ⟨c,k⟩ eq
    subst i
    by_contra a
    have g : Hook D x y c := ⟨a,k⟩
    have t := h x y c g
    exact no ⟨!c,x,y,ax,ay,Or.inl t,Or.inl (h y x c g.symm),
      fun e => a (marked_loose p t _ e)⟩

variable [Finite X] {P Q : PB X}

theorem pb_ambient (h : Natural P Q) : Natural P.val Q.val := by
  obtain ⟨g,k,l,r,t,w⟩ := h
  exact ⟨g.val,k.val,congrArg Subtype.val l,congrArg Subtype.val r,
    congrArg Subtype.val t,congrArg Subtype.val w⟩

theorem plain_reflects (p : Printed (rows P.val)) (q : Printed (rows Q.val)) :
    Natural P.val Q.val ↔ Natural P Q := by
  rw [pb_iso (printed_reduced (pb_pairs P) p) (printed_reduced (pb_pairs Q) q)]
  exact normal_iso ((paired_normal (pb_pairs P)).mpr p) ((paired_normal (pb_pairs Q)).mpr q)

end NormalDiagram

/-!
# The image of the inclusion on natural conjugacy classes

A hook opposite a singleton can be erased in the full partition monoid.
The resulting diagram is still paired. The witness on the hook side
can use a block of size three.
-/

namespace NormalDiagram

open DiagramInner

variable {X : Type} {P : Partition X} {i j : X} {x y : Palette X}

def eraseEnd (P : Partition X) (i : X) : Partition X :=
  mirror (trim (rows P) (fun a => a = i) true) * P * trim (rows P) (fun a => a = i) false

private theorem squeeze_trim (d : Bool)
    (h : Fits (squeeze (rows P) (twoEnds i j) (fun _ => j) j d) x y) :
    Fits (trim (rows P) (fun b => b = i) d) x y := by
  refine ⟨?_,?_⟩
  · rintro b c rfl rfl _
    exact Iff.rfl
  · intro z nz
    by_cases k : z = j
    · subst z
      exact h.2.2
    · exact h.2.1 z (fun u => u.elim nz k)

private theorem prepare_end (c : Bool) (n : i ≠ j)
    (b : Bad (rows P) (twoEnds i j) (fun _ => j))
    (a : LocalRow (rows P) (twoEnds i j) c x)
    (t : Fits (trim (rows P) (fun z => z = i) (!c)) x y) :
    ∃ w, Fits (squeeze (rows P) (twoEnds i j) (fun _ => j) j (!c)) w y ∧
      Safe (rows P) (twoEnds i j) c x w := by
  classical
  let w : Palette X := fun z => if twoEnds i j z then x j else x z
  have ext (z : X) (u : ¬ twoEnds i j z) : x z ↔ w z := by simp [w,u]
  have inn (z : X) (u : twoEnds i j z) : w z ↔ x j := by simp [w,u]
  have flat (d : Bool) : LocalRow (rows P) (twoEnds i j) d w :=
    fun u v hu hv _ => (inn u hu).trans (inn v hv).symm
  have aj : twoEnds i j j := Or.inr rfl
  refine ⟨w,⟨flat _,fun z u => (ext z u).symm.trans
    (t.2 z (fun h => u (Or.inl h))), (inn j aj).trans (t.2 j n.symm)⟩,flat c,?_⟩
  intro z u
  by_cases m : twoEnds i j z
  · have e := b.cover c z m (u.resolve_left (fun h => h m))
    exact (a z j m aj e).trans (inn z m).symm
  exact ext z m

theorem erase_eq (P : Partition X) (n : i ≠ j)
    (b : Bad (rows P) (twoEnds i j) (fun _ => j)) :
    mirror (squeeze (rows P) (twoEnds i j) (fun _ => j) j true) * P *
      squeeze (rows P) (twoEnds i j) (fun _ => j) j false = eraseEnd P i := by
  apply fits_ext
  intro u v
  constructor
  · rintro ⟨t,⟨s,h,k⟩,w⟩
    exact ⟨t,⟨s,squeeze_trim (P := P) (i := i) (j := j) (x := s) (y := u) true h,k⟩,
      squeeze_trim (P := P) (i := i) (j := j) (x := t) (y := v) false w⟩
  · rintro ⟨t,⟨s,h,k⟩,w⟩
    obtain ⟨s',a,sa⟩ := prepare_end (x := s) (y := u) false n b (local_fit k false) h
    obtain ⟨t',d,ta⟩ := prepare_end (x := t) (y := v) true n b (local_fit k true) w
    exact ⟨t',⟨s',a,repaint k sa ta⟩,d⟩

theorem erase_conjugate {c : Bool} (r : Reduced (rows P)) (h : Hook (rows P) i j c)
    (u : ¬ Marked (rows P) (i,!c)) : Natural P (eraseEnd P i) :=
  natural_iff.mpr ⟨_,_,squeeze_stabilizes (hook_bad r h u) (show twoEnds i j j from Or.inr rfl),
    erase_eq P h.1 (hook_bad r h u)⟩

variable [Finite X]

theorem erase_pairs (p : Pairs (rows P)) (i : X) : Pairs (rows (eraseEnd P i)) := by
  have g (d : Bool) := trim_pairs (A := fun b => b = i) (r := i) p rfl d
  exact pairs_mul (pairs_mul (mirror_pairs (g true)) p) (g false)

theorem erase_smaller {c : Bool} (h : Hook (rows P) i j c) :
    activeCount (eraseEnd P i) < activeCount P := by
  let A := fun b => b = i
  have a := active_pair h.1 h.2
  apply active_lt _ i a (trim_inside (A := A) P i rfl)
  intro k b
  exact trim_outside (A := A) k (fun e => a (e ▸ b)) b

theorem plain_representative (T : PB X) :
    ∃ Q : PB X, Natural T.val Q.val ∧ Printed (rows Q.val) := by
  classical
  have e : ∃ k, ∃ Q : PB X, Natural T.val Q.val ∧ activeCount Q.val = k :=
    ⟨_,T,Natural.refl _,rfl⟩
  obtain ⟨Q,b,v⟩ := Nat.find_spec e
  have m (S : PB X) (h : Natural Q.val S.val) : activeCount Q.val ≤ activeCount S.val := by
    rw [v]
    exact Nat.find_min' e ⟨S,b.trans h,rfl⟩
  have r := reduced_of_minimal Q (fun S h => m S (pb_ambient h))
  refine ⟨Q,b,?_⟩
  intro i j c g
  by_contra u
  exact not_lt_of_ge (m ⟨_,erase_pairs (pb_pairs Q) i⟩ (erase_conjugate r g u)) (erase_smaller g)

/-- Ambient conjugacy between partial Brauer diagrams amounts to equality
of the plain orbits obtained by reductions and erasures. -/
theorem ambient_criterion (S T : PB X) :
    Natural S.val T.val ↔ ∃ P Q : PB X, Printed (rows P.val) ∧ Printed (rows Q.val) ∧
      Natural S.val P.val ∧ Natural T.val Q.val ∧ SameShape (rows P.val) (rows Q.val) := by
  constructor
  · intro h
    obtain ⟨P,s,p⟩ := plain_representative S
    obtain ⟨Q,t,q⟩ := plain_representative T
    exact ⟨P,Q,p,q,s,t,(normal_iso ((paired_normal (pb_pairs P)).mpr p)
      ((paired_normal (pb_pairs Q)).mpr q)).mp (s.symm.trans (h.trans t))⟩
  · rintro ⟨P,Q,_,_,s,t,e,a⟩
    exact s.trans ((relabel_natural e a).trans t.symm)

end NormalDiagram

/-!
# Two failures in degree three

The upper hook 01 faces a lower through end and a singleton. The
remaining upper end 2 is joined to lower 0. All indices are zero-based.
-/

namespace NormalDiagram

variable {X : Type} {D E : Diagram X}

theorem SameShape.printed (h : SameShape D E) (p : Printed E) : Printed D := by
  obtain ⟨e,k⟩ := h
  intro i j c g d
  have a : Hook E (e i) (e j) c := ⟨fun w => g.1 (e.injective w),(k i j c c).mpr g.2⟩
  obtain ⟨x,_,t⟩ := p (e i) (e j) c a d
  refine ⟨e.symm x,trivial,(k _ _ _ _).mp ?_⟩
  rwa [e.apply_symm_apply]

theorem reduced_not_printed [Finite X] (P : PB X)
    (r : Reduced (rows P.val)) (u : ¬ Printed (rows P.val)) :
    ¬ ∃ Q : PB X, Natural P Q ∧ Printed (rows Q.val) := by
  rintro ⟨Q,h,p⟩
  exact u (((pb_iso r (printed_reduced (pb_pairs Q) p)).mp h).printed p)

def threeLabel (z : Fin 3 × Bool) : ℕ :=
  if z.2 then z.1.val + 1 else if z.1.val = 2 then 1 else 0

@[instance_reducible] def threeDiagram : Diagram (Fin 3) := Setoid.ker threeLabel

set_option maxRecDepth 3000 in
theorem three_pairs : Pairs threeDiagram := by
  change ∀ a b c d, threeLabel a = threeLabel b → threeLabel a = threeLabel c →
    threeLabel a = threeLabel d → b = c ∨ b = d ∨ c = d
  decide

theorem three_reduced : Reduced threeDiagram := by
  change ∀ i j : Fin 3, ∀ c : Bool, (i ≠ j ∧ threeLabel (i,c) = threeLabel (j,c)) →
    (∀ z : Fin 3, threeLabel (i,!c) = threeLabel (z,!c) → i = z) ∧
    ((∀ d : Bool, ∃ z : Fin 3, True ∧ threeLabel (i,!c) = threeLabel (z,d)) ∨
      ∀ d : Bool, ∃ z : Fin 3, True ∧ threeLabel (j,!c) = threeLabel (z,d))
  decide

theorem three_not_printed : ¬ Printed threeDiagram := by
  intro h
  have k := h 1 0 false ⟨by decide,rfl⟩ false
  obtain ⟨x,_,a⟩ := k
  have n : ∀ y : Fin 3, threeLabel (1,true) ≠ threeLabel (y,false) := by decide
  exact n x a

def obstruction : PB (Fin 3) :=
  ⟨(partEquiv _).symm threeDiagram,show Pairs (rows ((partEquiv _).symm threeDiagram)) by
    rw [form_rows]
    exact three_pairs⟩

theorem obstruction_rows : rows obstruction.val = threeDiagram := form_rows _

/-- No representative of this class satisfies the printed hook condition. -/
theorem no_printed_representative :
    ¬ ∃ Q : PB (Fin 3), Natural obstruction Q ∧ Printed (rows Q.val) := by
  apply reduced_not_printed
  · rw [obstruction_rows]
    exact three_reduced
  · rw [obstruction_rows]
    exact three_not_printed

/-- Restricting the full partition relation gives strictly more pairs. -/
theorem ambient_strict :
    ∃ Q : PB (Fin 3), Natural obstruction.val Q.val ∧ ¬ Natural obstruction Q := by
  obtain ⟨Q,h,p⟩ := plain_representative obstruction
  exact ⟨Q,h,fun k => no_printed_representative ⟨Q,k,p⟩⟩

end NormalDiagram
