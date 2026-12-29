import SpeciesThin
import SpeciesNormalIso
import SpeciesSqueeze

/-!
# Internal partial Brauer conjugacy

The reduced condition admits a hook facing one through end and one
singleton. Definition 5.12 requires both opposite ends to be through.
-/

namespace NormalDiagram

open DiagramInner Equiv

variable {X : Type}

def Hook (D : Diagram X) (i j : X) (c : Bool) : Prop :=
  i ≠ j ∧ D.r (i,c) (j,c)

def Loose (D : Diagram X) (i : X) (c : Bool) : Prop :=
  ∀ j, D.r (i,c) (j,c) → i = j

def Reduced (D : Diagram X) : Prop :=
  ∀ i j c, Hook D i j c → Loose D i (!c) ∧
    (Marked D (i,!c) ∨ Marked D (j,!c))

def Printed (D : Diagram X) : Prop :=
  ∀ i j c, Hook D i j c → Marked D (i,!c)

variable {D : Diagram X} {i j : X} {c : Bool}

theorem Hook.symm (a : Hook D i j c) : Hook D j i c := ⟨a.1.symm,D.iseqv.symm a.2⟩

theorem marked_loose (p : Pairs D) (m : Marked D (i,c)) : Loose D i c := by
  obtain ⟨k,_,h⟩ := m (!c)
  intro j a
  by_contra n
  have e := p.unique a h (fun t => n (congrArg Prod.fst t)) (by simp)
  simp at e

theorem printed_reduced (p : Pairs D) (m : Printed D) : Reduced D := by
  intro i j c a
  exact ⟨marked_loose p (m i j c a),Or.inl (m i j c a)⟩

theorem pairs_separate {T : Partition X} (t : Separate T) : Pairs (rows T) := by
  have e (w : X × Bool) (a b : X × Bool) (x : (rows T).r w a) (y : (rows T).r w b)
      (h : a.2 = b.2) : a = b := by
    rcases a with ⟨i,c⟩
    rcases b with ⟨j,d⟩
    change c = d at h
    subst d
    exact Prod.ext (t _ _ _ ((rows T).iseqv.trans ((rows T).iseqv.symm x) y)) rfl
  intro z a b d u v w
  by_cases h : a.2 = b.2
  · exact Or.inl (e z a b u v h)
  by_cases k : a.2 = d.2
  · exact Or.inr (Or.inl (e z a d u w k))
  have same (i j l : Bool) (x : i ≠ j) (y : i ≠ l) : j = l := by
    cases i <;> cases j <;> cases l <;> first | rfl | contradiction
  have eq : b.2 = d.2 := same _ _ _ h k
  exact Or.inr (Or.inr (e z b d v w eq))

theorem pairs_wire (e : Perm X) : Pairs (rows (wire e)) := by
  apply pairs_separate
  intro i j c h
  cases c
  · have a := eq_bits.mp h _ _ (wire_forward e (dot i))
    exact (a.mp rfl).symm
  · have a := eq_bits.mp h _ _ (wire_back e.symm (dot i))
    exact (a.mp rfl).symm

theorem pairs_identity : Pairs (rows (1 : Partition X)) := by
  apply pairs_separate
  intro i j c h
  have a := eq_bits.mp h _ _ (show Fits (1 : Partition X) (dot i) (dot i) from rfl)
  cases c <;> exact (a.mp rfl).symm

/-- The usual partial Brauer submonoid (every block has size at most two). -/
def partialBrauer (X : Type) [Finite X] : Submonoid (Partition X) where
  carrier := {P | Pairs (rows P)}
  one_mem' := pairs_identity
  mul_mem' := pairs_mul

abbrev PB (X : Type) [Finite X] := ↥(partialBrauer X)

theorem pb_pairs [Finite X] (P : PB X) : Pairs (rows P.val) := P.property

def pairBit (i j : X) : Palette X := fun a => i = a ∨ j = a

def Lines (P : Partition X) (c : Bool) (u v : Palette X) : Prop :=
  if c then Fits P v u else Fits P u v

variable {P E : Partition X}

theorem Lines.bits {u v : Palette X} (t : Lines P c u v) {a b : X} {d : Bool}
    (h : (rows P).r (a,c) (b,d)) (n : c ≠ d) : u a ↔ v b := by
  cases c <;> cases d
  · exact (n rfl).elim
  · exact eq_bits.mp h _ _ (show Fits P u v from t)
  · exact eq_bits.mp h _ _ (show Fits P v u from t)
  · exact (n rfl).elim

theorem Lines.of_colour {f : X × Bool → Prop}
    (t : ∀ p q, (rows P).r p q → (f p ↔ f q)) (c : Bool) :
    Lines P c (fun x => f (x,c)) (fun x => f (x,!c)) := by
  have k : Fits P (fun x => f (x,false)) (fun x => f (x,true)) := by
    apply fits_of_bits
    intro i j a b h
    cases a <;> cases b <;> exact t _ _ h
  cases c <;> exact k

theorem hook_bits (p : Pairs (rows P)) (h : Hook (rows P) i j c) :
    Lines P c (pairBit i j) blank := by
  let f := (rows P).r (i,c)
  have t : ∀ a b, (rows P).r a b → (f a ↔ f b) :=
    fun _ _ a => ⟨fun u => (rows P).iseqv.trans u a,
      fun v => (rows P).iseqv.trans v ((rows P).iseqv.symm a)⟩
  have block (z : X × Bool) : f z ↔ (i,c) = z ∨ (j,c) = z := by
    constructor
    · intro k
      by_cases e : (i,c) = z
      · exact Or.inl e
      exact Or.inr (p.unique h.2 k (fun a => h.1 (congrArg Prod.fst a)) e)
    · rintro (rfl|rfl)
      · exact (rows P).iseqv.refl _
      · exact h.2
  have a : (fun x => f (x,c)) = pairBit i j := by
    funext x
    simp [block,pairBit]
  have b : (fun x => f (x,!c)) = blank := by
    funext x
    simp [block,blank]
  have k := Lines.of_colour t c
  rwa [a,b] at k

private theorem loose_bits (hi : Loose (rows P) i c) (hj : Loose (rows P) j c) :
    ∃ u, Lines P c (pairBit i j) u := by
  let f := fun z => (rows P).r (i,c) z ∨ (rows P).r (j,c) z
  have t : ∀ a b, (rows P).r a b → (f a ↔ f b) := by
    intro a b k
    have e (z : X × Bool) : (rows P).r z a ↔ (rows P).r z b :=
      ⟨fun x => (rows P).iseqv.trans x k,fun y => (rows P).iseqv.trans y ((rows P).iseqv.symm k)⟩
    exact or_congr (e _) (e _)
  have a : (fun x => f (x,c)) = pairBit i j := by
    funext x
    apply propext
    constructor
    · exact Or.imp (hi _) (hj _)
    · rintro (rfl|rfl)
      · exact Or.inl ((rows P).iseqv.refl _)
      · exact Or.inr ((rows P).iseqv.refl _)
  have k := Lines.of_colour t c
  rw [a] at k
  exact ⟨_,k⟩

/-- An opposite hook would destroy a through string or join it to a second one. -/
theorem separated_reduced (hp : Reduced (rows P)) (pe : Pairs (rows E))
    (l : E * P = P) (r : P * E = P) : Separate E := by
  intro i j c hij
  by_contra n
  have h : Hook (rows P) i j c := ⟨n,side_inclusion l r _ _ _ hij⟩
  obtain ⟨li,m⟩ := hp i j c h
  have lj := (hp j i c h.symm).1
  obtain ⟨u,b⟩ := loose_bits li lj
  have k := hook_bits pe (show Hook (rows E) i j c from ⟨n,hij⟩)
  have v : Lines P (!c) blank u := by
    cases c
    · change Fits P u blank
      rw [← r]
      exact ⟨_,b,k⟩
    · change Fits P blank u
      rw [← l]
      exact ⟨_,k,b⟩
  have dead (z : X) (a : pairBit i j z) (t : Marked (rows P) (z,!c)) : False := by
    obtain ⟨x,_,e⟩ := t c
    have neq : (!c) ≠ c := by simp
    exact (v.bits e neq).mpr ((b.bits e neq).mp a)
  exact m.elim (dead i (Or.inl rfl)) (dead j (Or.inr rfl))

end NormalDiagram
