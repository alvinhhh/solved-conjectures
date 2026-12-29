import SpeciesRepaint
import SpeciesNatural

/-!
# Factoring the stabilizer through one retained index

The colour on one distinguished block of each row is stored at r. All
other colours on the compressed set are forgotten. An intermediate
colouring that respects the blocks of both rows must be constant there.
-/

namespace NormalDiagram

open DiagramInner InnerMatrix InnerCuts

variable {X : Type}

def mirror (P : Partition X) : Partition X := ⟨flip P.val,closed_flip P.property⟩

def squeeze (D : Diagram X) (A : X → Prop) (f : Bool → X) (r : X) (c : Bool) :
    Partition X where
  val := ⟨fun u w => LocalRow D A c u ∧ (∀ i, ¬ A i → (u i ↔ w i)) ∧ (u (f c) ↔ w r)⟩
  property := by
    constructor
    · intro u w h
      exact ⟨fun i j ai aj k => not_congr (h.1 i j ai aj k),
        fun i a => not_congr (h.2.1 i a),not_congr h.2.2⟩
    · intro I u w h
      exact ⟨fun i j ai aj k => exists_congr fun z => (h z).1 i j ai aj k,
        fun i a => exists_congr fun z => (h z).2.1 i a,exists_congr fun z => (h z).2.2⟩

variable {D : Diagram X} {P : Partition X} {A : X → Prop}
    {f : Bool → X} {r : X} {c : Bool} {u v w : Palette X}

private theorem Bad.safe_of_join (b : Bad D A f)
    (h : Fits (squeeze D A f r c) u w) (k : Fits (squeeze D A f r (!c)) v w)
    (a : LocalRow D A c v) : Safe D A c v u := by
  refine ⟨h.1,fun i s => ?_⟩
  by_cases hi : A i
  · have t := b.cover c i hi (s.resolve_left (fun g => g hi))
    exact (both_constant b.conn a k.1 i (f (!c)) hi (b.inside _)).trans
      (k.2.2.trans (h.2.2.symm.trans (h.1 _ _ hi (b.inside _) t).symm))
  · exact (k.2.1 i hi).trans (h.2.1 i hi).symm

private theorem Bad.join_of_local (b : Bad D A f) (ar : A r) (a : LocalRow D A c u) :
    ∃ v w, Fits (squeeze D A f r c) u w ∧ Fits (squeeze D A f r (!c)) v w ∧
      Safe D A c u v := by
  classical
  let v : Palette X := fun i => if A i then u (f c) else u i
  have out (i : X) (h : ¬ A i) : u i ↔ v i := by simp [v,h]
  have inside (i : X) (h : A i) : v i ↔ u (f c) := by simp [v,h]
  have flat (d : Bool) : LocalRow D A d v :=
    fun i j hi hj _ => (inside i hi).trans (inside j hj).symm
  refine ⟨v,v,⟨a,out,(inside r ar).symm⟩,
    ⟨flat _,fun _ _ => Iff.rfl,(inside _ (b.inside _)).trans (inside r ar).symm⟩,flat c,?_⟩
  intro i k
  by_cases hi : A i
  · have t := b.cover c i hi (k.resolve_left (fun g => g hi))
    exact (a _ _ hi (b.inside _) t).trans (inside _ hi).symm
  · exact out i hi

theorem squeeze_stabilizes (b : Bad (rows P) A f) (ar : A r) :
    unitAt (squeeze (rows P) A f r false * mirror (squeeze (rows P) A f r true)) P := by
  constructor
  · apply fits_ext
    intro x y
    constructor
    · rintro ⟨v,⟨w,h,k⟩,t⟩
      exact repaint t (b.safe_of_join h k (local_fit t false)) (local_fit t true).safe
    · intro t
      obtain ⟨v,w,h,k,s⟩ := b.join_of_local ar (local_fit t false)
      exact ⟨v,⟨w,h,k⟩,repaint t s (local_fit t true).safe⟩
  · apply fits_ext
    intro x y
    constructor
    · rintro ⟨v,t,w,h,k⟩
      exact repaint t (local_fit t false).safe (b.safe_of_join (c := true) k h (local_fit t true))
    · intro t
      obtain ⟨v,w,h,k,s⟩ := b.join_of_local ar (local_fit t true)
      exact ⟨v,repaint t (local_fit t false).safe s,w,k,h⟩

/-- An inactive index consists of two isolated singletons. -/
def dot (x : X) : Palette X := fun i => i = x

def Inactive (P : Partition X) (i : X) : Prop :=
  Fits P (dot i) blank ∧ Fits P blank (dot i)

theorem active_pair {i j : X} {c : Bool} (n : i ≠ j) (h : (rows P).r (i,c) (j,c)) :
    ¬ Inactive P i := by
  intro k
  apply n
  cases c
  · exact ((eq_bits.mp h _ _ k.1).mp rfl).symm
  · exact ((eq_bits.mp h _ _ k.2).mp rfl).symm

theorem active_of_large (l : Large A) (hc : Connected (rows P) A) (i : X) (hi : A i) :
    ¬ Inactive P i := by
  intro h
  have only (j : X) (hj : A j) : i = j := by
    apply hc (fun z => i = z) _ i j hi hj rfl
    rintro x y _ _ ⟨d,k⟩ rfl
    exact Classical.byContradiction fun n => active_pair n k h
  obtain ⟨x,y,hx,hy,n⟩ := l
  exact n ((only x hx).symm.trans (only y hy))

theorem forget_inside (P : Partition X) (f : Bool → X) (r : X) (i : X) (hi : A i) (hr : i ≠ r) :
    Inactive (mirror (squeeze (rows P) A f r true) * P * squeeze (rows P) A f r false) i := by
  have a (d : Bool) : Fits (squeeze (rows P) A f r d) blank (dot i) := by
    refine ⟨fun _ _ _ _ _ => Iff.rfl,?_,⟨False.elim, fun h => hr (Eq.symm h)⟩⟩
    exact fun j nj => ⟨False.elim,fun t => nj (t.symm ▸ hi)⟩
  exact ⟨⟨blank,⟨blank,a true,fits_blank P⟩,fits_blank _⟩,
    ⟨blank,⟨blank,fits_blank (squeeze (rows P) A f r true),fits_blank P⟩,a false⟩⟩

theorem forget_outside (b : Bad (rows P) A f) (ar : A r) (i : X) (ni : ¬ A i)
    (h : Inactive P i) :
    Inactive (mirror (squeeze (rows P) A f r true) * P * squeeze (rows P) A f r false) i := by
  have ne (j : X) (a : A j) : ¬ dot i j := fun e => ni (e ▸ a)
  have a (d : Bool) : Fits (squeeze (rows P) A f r d) (dot i) (dot i) :=
    ⟨fun j k aj ak _ => iff_of_false (ne j aj) (ne k ak),fun _ _ => Iff.rfl,
      iff_of_false (ne _ (b.inside _)) (ne _ ar)⟩
  exact ⟨⟨blank,⟨dot i,a true,h.1⟩,fits_blank _⟩,
    ⟨dot i,⟨blank,fits_blank (squeeze (rows P) A f r true),h.2⟩,a false⟩⟩

end NormalDiagram
