import BandDomains

namespace BandTables
open InnerMatrix InnerCuts

variable {X : Type} {S : Submonoid (Function.End X)}

/-- The value map and the position classes of an arrow. The lifts are not stored. -/
structure Table (S : Submonoid (Function.End X)) where
  dom : Set S
  value : X → X → Prop
  pos : X → X → Prop

/-- This test uses one endomorphism and no information about the other lift. -/
def outLift (T : Table S) (h : S) : Prop :=
  (∀ a b, T.value a b ↔ a ∈ support T.dom ∧ h.val a = b) ∧ ∀ i, T.pos (h.val i) i

def inLift (T : Table S) (g : S) : Prop :=
  (∀ i j, T.pos i j ↔ ker T.dom (g.val i) j) ∧ ∀ a b, T.value a b → g.val b = a

def Valid (T : Table S) : Prop :=
  Cut S T.dom ∧ (∃ h, outLift T h) ∧ (∃ g, inLift T g)

def decode (T : Table S) : Graph S :=
  ⟨fun x y => x ∈ T.dom ∧ ∀ i j, T.pos i j → T.value (x.val j) (y.val i)⟩

def tab (D : Set S) (g h : S) : Table S :=
  ⟨D,fun a b => a ∈ support D ∧ h.val a = b,fun i j => ker D (g.val i) j⟩

theorem tab_decode (D : Set S) (g h : S) : decode (tab D g h) = graph D g h := by
  apply Graph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨hx,c⟩
    refine ⟨hx,Subtype.ext (funext fun i => ?_)⟩
    exact (c i (g.val i) (fun _ _ => rfl)).2
  · rintro ⟨hx,rfl⟩
    exact ⟨hx,fun i j e => ⟨⟨x,hx,j,rfl⟩,congrArg h.val (e x hx).symm⟩⟩

theorem tab_valid {D : Set S} {g h : S} (hd : Cut S D) (p : localPair D g h) :
    Valid (tab D g h) := by
  refine ⟨hd,⟨h,fun _ _ => Iff.rfl,?_⟩,⟨g,fun _ _ => Iff.rfl,?_⟩⟩
  · exact fun i x hx => congrArg (fun z : S => z.val i) (p x hx).2
  · rintro _ _ ⟨⟨x,hx,i,rfl⟩,rfl⟩
    exact congrArg (fun z : S => z.val i) (p x hx).1

theorem lifts {T : Table S} {g h : S} (ho : outLift T h) (hi : inLift T g) :
    T = tab T.dom g h ∧ localPair T.dom g h := by
  constructor
  · have hv := funext fun a => funext fun b => propext (ho.1 a b)
    have hp := funext fun i => funext fun j => propext (hi.1 i j)
    cases T
    exact congrArg₂ (Table.mk _) hv hp
  · intro x hx
    constructor
    · exact Subtype.ext (funext fun i =>
        hi.2 _ _ ((ho.1 _ _).mpr ⟨⟨x,hx,i,rfl⟩,rfl⟩))
    · exact Subtype.ext (funext fun i => (hi.1 _ _).mp (ho.2 i) x hx)

theorem valid_iff (T : Table S) :
    Valid T ↔ ∃ (D : Set S) (g h : S), Cut S D ∧ localPair D g h ∧ T = tab D g h := by
  constructor
  · rintro ⟨hd,⟨h,ho⟩,g,hi⟩
    exact ⟨_,g,h,hd,(lifts ho hi).2,(lifts ho hi).1⟩
  · rintro ⟨D,g,h,hd,p,rfl⟩
    exact tab_valid hd p

theorem graph_dom {D E : Set S} {g h k l : S}
    (e : graph D g h = graph E k l) : D = E := by
  ext x
  constructor
  · intro hx
    have t : (graph D g h).rel x (h*x*g) := ⟨hx,rfl⟩
    rw [e] at t
    exact t.1
  · intro hx
    have t : (graph E k l).rel x (l*x*k) := ⟨hx,rfl⟩
    rw [← e] at t
    exact t.1

theorem unique {T U : Table S} (hc : Constants S) (ht : Valid T) (hu : Valid U)
    (e : decode T = decode U) : T = U := by
  obtain ⟨D,g,h,hd,p,rfl⟩ := (valid_iff _).mp ht
  obtain ⟨E,k,l,_,_,rfl⟩ := (valid_iff _).mp hu
  rw [tab_decode, tab_decode] at e
  obtain rfl := graph_dom e
  have same (x : S) (hx : x ∈ D) (i : X) :
      h.val (x.val (g.val i)) = l.val (x.val (k.val i)) := by
    have t : (graph D g h).rel x (h*x*g) := ⟨hx,rfl⟩
    rw [e] at t
    exact congrArg (fun z : S => z.val i) t.2.symm
  have hv (a : X) (ha : a ∈ support D) : h.val a = l.val a := by
    obtain ⟨c,hc',eq⟩ := probes hc hd ha
    simpa only [eq] using same c hc' a
  have hp (i : X) : ker D (g.val i) (k.val i) := by
    intro x hx
    have t := same x hx i
    rw [← hv _ ⟨x,hx,k.val i,rfl⟩] at t
    have b (j : X) : g.val (h.val (x.val j)) = x.val j :=
      congrArg (fun z : S => z.val j) (p x hx).1
    simpa only [b] using congrArg g.val t
  unfold tab
  apply congrArg₂ (Table.mk D)
  · funext a b
    exact propext (and_congr_right fun ha => by rw [hv _ ha])
  · funext i j
    exact propext ⟨fun f x hx => (hp i x hx).symm.trans (f x hx),
      fun f x hx => (hp i x hx).trans (f x hx)⟩

theorem description (hc : Constants S) (r : Graph S) :
    r ∈ Inn S ↔ ∃! T : Table S, Valid T ∧ decode T = r := by
  rw [normal_form]
  constructor
  · rintro ⟨D,g,h,hd,p,rfl⟩
    have v := tab_valid hd p
    exact ⟨tab D g h,⟨v,tab_decode _ _ _⟩,
      fun U hu => unique hc hu.1 v (hu.2.trans (tab_decode _ _ _).symm)⟩
  · rintro ⟨T,⟨hv,rfl⟩,_⟩
    obtain ⟨D,g,h,hd,p,rfl⟩ := (valid_iff _).mp hv
    exact ⟨D,g,h,hd,p,(tab_decode _ _ _).symm⟩

end BandTables

#print axioms BandTables.Table
#print axioms BandTables.outLift
#print axioms BandTables.inLift
#print axioms BandTables.Valid
#print axioms BandTables.decode
#print axioms BandTables.tab
#print axioms BandTables.tab_decode
#print axioms BandTables.tab_valid
#print axioms BandTables.lifts
#print axioms BandTables.valid_iff
#print axioms BandTables.graph_dom
#print axioms BandTables.unique
#print axioms BandTables.description
