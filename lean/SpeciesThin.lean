import SpeciesColour
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic

/-!
# Partial matchings are closed under stacking

Initially each block contains at most two free ends. Join one upper and one
lower end, then erase both from the free set. If these ends were in different
blocks, each block can contribute at most one free end to the merged block.
-/

namespace NormalDiagram

open DiagramInner

variable {Z X : Type}

def Tiny (f : Z → Prop) : Prop :=
  ∀ p q r, f p → f q → f r → p = q ∨ p = r ∨ q = r

def Pairs (D : Setoid Z) : Prop := ∀ p, Tiny (D.r p)

theorem Pairs.unique {D : Setoid Z} (h : Pairs D) {p q r : Z} (hq : D.r p q)
    (hr : D.r p r) (a : p ≠ q) (b : p ≠ r) : q = r :=
  ((h p p q r (D.iseqv.refl p) hq hr).resolve_left a).resolve_left b

theorem Tiny.pull {f : Z → Prop} (t : Tiny f) (u : X → Z) (hu : Function.Injective u)
    {g : X → Prop} (hg : ∀ i, g i → f (u i)) : Tiny g := by
  intro p q r a b c
  exact (t _ _ _ (hg p a) (hg q b) (hg r c)).imp (fun x => hu x) (Or.imp (fun x => hu x) (fun x => hu x))

private theorem fuse {s t f g : Z → Prop} (a b : Z) (sub : ∀ p, t p → s p)
    (fa : s a ∧ f a) (gb : s b ∧ g b) (na : ¬ t a) (nb : ¬ t b)
    (hf : Tiny (fun x => s x ∧ f x)) (hg : Tiny (fun x => s x ∧ g x)) :
    Tiny (fun x => t x ∧ (f x ∨ g x)) := by
  have one (v : Z → Prop) (z : Z) (fv : s z ∧ v z) (n : ¬ t z)
      (h : Tiny (fun x => s x ∧ v x)) (x y : Z) (hx : t x) (hy : t y)
      (vx : v x) (vy : v y) : x = y := by
    have k := h z x y fv ⟨sub x hx,vx⟩ ⟨sub y hy,vy⟩
    exact (k.resolve_left (fun e => n (e.symm ▸ hx))).resolve_left (fun e => n (e.symm ▸ hy))
  have l := one f a fa na hf
  have r := one g b gb nb hg
  rintro x y z ⟨hx,ax|ax⟩ ⟨hy,ay|ay⟩ ⟨hz,az|az⟩
  · exact Or.inl (l _ _ hx hy ax ay)
  · exact Or.inl (l _ _ hx hy ax ay)
  · exact Or.inr (Or.inl (l _ _ hx hz ax az))
  · exact Or.inr (Or.inr (r _ _ hy hz ay az))
  · exact Or.inr (Or.inr (l _ _ hy hz ay az))
  · exact Or.inr (Or.inl (r _ _ hx hz ax az))
  · exact Or.inl (r _ _ hx hy ax ay)
  · exact Or.inl (r _ _ hx hy ax ay)

abbrev Ends (X : Type) := Bool × X × Bool

/-- Each layer has its own row relation. -/
@[instance_reducible] def layer (P Q : Partition X) (c : Bool) := rows (if c then Q else P)

def free (s : Finset X) (p : Ends X) : Prop := p.1 = p.2.2 ∨ p.2.1 ∉ s

def Colour (P Q : Partition X) (s : Finset X) (f : Ends X → Prop) : Prop :=
  (∀ c x y, (layer P Q c).r x y → (f (c,x) ↔ f (c,y))) ∧
  ∀ i ∈ s, f (false,i,true) ↔ f (true,i,false)

private theorem Colour.join {P Q : Partition X} {s : Finset X}
    {f g : Ends X → Prop} (a : Colour P Q s f) (b : Colour P Q s g) :
    Colour P Q s (fun z => f z ∨ g z) :=
  ⟨fun c i j k => or_congr (a.1 c i j k) (b.1 c i j k),
    fun i e => or_congr (a.2 i e) (b.2 i e)⟩

private theorem lift_colour [DecidableEq X] {P Q : Partition X} {s : Finset X}
    {f : Ends X → Prop} {i : X} (h : Colour P Q s f)
    (e : f (false,i,true) ↔ f (true,i,false)) : Colour P Q (insert i s) f := by
  refine ⟨h.1,?_⟩
  intro j k
  rcases Finset.mem_insert.mp k with rfl|m
  · exact e
  · exact h.2 j m

private theorem sparse_colour {P Q : Partition X} (p : Pairs (rows P)) (q : Pairs (rows Q))
    (s : Finset X) (z : Ends X) :
    ∃ f, Colour P Q s f ∧ f z ∧ Tiny (fun w => free s w ∧ f w) := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    let d := layer P Q z.1
    let f : Ends X → Prop := fun w => w.1 = z.1 ∧ d.r z.2 w.2
    refine ⟨f,⟨?_,by simp⟩,⟨rfl,d.iseqv.refl _⟩,?_⟩
    · intro c i j h
      by_cases k : c = z.1
      · subst c
        exact ⟨fun a => ⟨rfl,d.iseqv.trans a.2 h⟩,
          fun b => ⟨rfl,d.iseqv.trans b.2 (d.iseqv.symm h)⟩⟩
      · exact iff_of_false (fun v => k v.1) (fun v => k v.1)
    · have hd : Pairs d := by
        unfold d layer
        cases z.1
        · exact p
        · exact q
      rintro a b c ⟨_,e,u⟩ ⟨_,l,v⟩ ⟨_,m,w⟩
      exact (hd _ _ _ _ u v w).imp (Prod.ext (e.trans l.symm))
        (Or.imp (Prod.ext (e.trans m.symm)) (Prod.ext (l.trans m.symm)))
  | @insert i s hi ih =>
    let a : Ends X := (false,i,true)
    let b : Ends X := (true,i,false)
    have sub (w : Ends X) : free (insert i s) w → free s w :=
      fun h => h.imp_right fun k g => k (Finset.mem_insert_of_mem g)
    have ha : free s a := Or.inr hi
    have hb : free s b := Or.inr hi
    have na : ¬ free (insert i s) a := by simp [free,a]
    have nb : ¬ free (insert i s) b := by simp [free,b]
    obtain ⟨f,t,e,u⟩ := ih z
    by_cases h : f a ↔ f b
    · exact ⟨f,lift_colour t h,e,
        u.pull id Function.injective_id (fun x k => ⟨sub x k.1,k.2⟩)⟩
    by_cases k : f a
    · obtain ⟨g,l,y,v⟩ := ih b
      exact ⟨_,lift_colour (t.join l) (iff_of_true (Or.inl k) (Or.inr y)),
        Or.inl e,fuse a b sub ⟨ha,k⟩ ⟨hb,y⟩ na nb u v⟩
    · have k' : f b := Classical.byContradiction fun n => h (iff_of_false k n)
      obtain ⟨g,l,y,v⟩ := ih a
      exact ⟨_,lift_colour (t.join l) (iff_of_true (Or.inr y) (Or.inl k')),
        Or.inl e,fuse b a sub ⟨hb,k'⟩ ⟨ha,y⟩ nb na u v⟩

/-- Composition preserves the block-size restriction of the partial Brauer monoid. -/
theorem pairs_mul [Finite X] {P Q : Partition X} (p : Pairs (rows P)) (q : Pairs (rows Q)) :
    Pairs (rows (P*Q)) := by
  classical
  let := Fintype.ofFinite X
  let out : X × Bool → Ends X := fun z => (z.2,z)
  intro z
  obtain ⟨f,h,hz,th⟩ := sparse_colour p q Finset.univ (out z)
  let u : Palette X := fun i => f (false,i,false)
  let v : Palette X := fun i => f (false,i,true)
  let w : Palette X := fun i => f (true,i,true)
  have t : Fits P u v := by
    apply fits_of_bits
    intro i j c d k
    have key := h.1 false (i,c) (j,d) k
    cases c <;> cases d <;> exact key
  have l : Fits Q v w := by
    apply fits_of_bits
    intro i j c d k
    have key := h.1 true (i,c) (j,d) k
    have e (a : Bool) (b : X) : side a v w b ↔ f (true,b,a) := by
      cases a
      · exact h.2 b (Finset.mem_univ _)
      · rfl
    exact (e c i).trans (key.trans (e d j).symm)
  refine th.pull out (fun _ _ e => congrArg Prod.snd e) (fun a k => ⟨Or.inl rfl,?_⟩)
  have key := (eq_bits (P := P*Q) (i := z.1) (j := a.1) (c := z.2) (d := a.2)).mp k u w
    ⟨v,t,l⟩
  have e (a : X × Bool) : side a.2 u w a.1 = f (out a) := by
    rcases a with ⟨i,c⟩
    cases c <;> rfl
  rw [e,e] at key
  exact key.mp hz

end NormalDiagram
