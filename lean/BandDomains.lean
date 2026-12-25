import InnerCuts
import Mathlib.Algebra.Group.End

namespace BandTables
open InnerMatrix InnerCuts
variable {X : Type} {S : Submonoid (Function.End X)}

/-- The range of values seen anywhere in the domain. -/
def support (D : Set S) : Set X := {a | ∃ x ∈ D, ∃ i, x.val i = a}

/-- Positions which cannot be distinguished by a member of the domain. -/
def ker (D : Set S) (i j : X) : Prop := ∀ x ∈ D, x.val i = x.val j

def fits (D : Set S) (x : S) : Prop :=
  (∀ i, x.val i ∈ support D) ∧ ∀ i j, ker D i j → x.val i = x.val j

theorem test_iff (g h a x : S) :
    x ∈ test g h a ↔
    (∀ i, g.val (h.val (x.val i)) = x.val i) ∧
    (∀ i, x.val (g.val (h.val i)) = x.val i) ∧
    (∀ i, a.val (h.val (x.val i)) = h.val (x.val i)) ∧
    (∀ i, x.val (g.val (a.val i)) = x.val (g.val i)) := by
  constructor
  · rintro ⟨⟨p,q⟩,r,s⟩
    have p' (i : X) : g.val (h.val (x.val i)) = x.val i :=
      congrArg (fun t : S => t.val i) p
    have q' (i : X) : x.val (g.val (h.val i)) = x.val i :=
      congrArg (fun t : S => t.val i) q
    refine ⟨p',q',?_,?_⟩
    · intro i
      have hr : a.val (h.val (x.val (g.val (h.val i)))) = h.val (x.val (g.val (h.val i))) :=
        congrArg (fun t : S => t.val (h.val i)) r
      rwa [q'] at hr
    · intro i
      have hs : h.val (x.val (g.val (a.val i))) = h.val (x.val (g.val i)) :=
        congrArg (fun t : S => t.val i) s
      simpa only [p'] using congrArg (fun z => g.val z) hs
  · rintro ⟨p,q,r,s⟩
    exact ⟨⟨Subtype.ext (funext p),Subtype.ext (funext q)⟩,
      Subtype.ext (funext fun i => r (g.val i)),
      Subtype.ext (funext fun i => congrArg (fun z => h.val z) (s i))⟩

theorem recover {D : Set S} (hd : Cut S D) (x : S) : x ∈ D ↔ fits D x := by
  constructor
  · exact fun hx => ⟨fun i => ⟨x,hx,i,rfl⟩, fun _ _ e => e x hx⟩
  induction hd with
  | all => exact fun _ => Set.mem_univ _
  | @add D g h a _ ih =>
    rintro ⟨im,eq⟩
    constructor
    · apply ih
      constructor
      · intro i
        obtain ⟨y,hy,j,e⟩ := im i
        exact ⟨y,hy.1,j,e⟩
      · exact fun i j u => eq i j fun y hy => u y hy.1
    · apply (test_iff g h a x).mpr
      refine ⟨?_,?_,?_,?_⟩
      · intro i
        obtain ⟨y,hy,j,e⟩ := im i
        rw [← e]
        exact ((test_iff _ _ _ _).mp hy.2).1 j
      · exact fun i => eq _ _ fun y hy => ((test_iff _ _ _ _).mp hy.2).2.1 i
      · intro i
        obtain ⟨y,hy,j,e⟩ := im i
        rw [← e]
        exact ((test_iff _ _ _ _).mp hy.2).2.2.1 j
      · exact fun i => eq _ _ fun y hy => ((test_iff _ _ _ _).mp hy.2).2.2.2 i

theorem cut_ext {D E : Set S} (hd : Cut S D) (he : Cut S E)
    (hs : support D = support E) (hk : ker D = ker E) : D = E := by
  ext x
  rw [recover hd, recover he]
  unfold fits
  rw [hs,hk]

def Constants (S : Submonoid (Function.End X)) : Prop :=
  ∀ a : X, ∃ c : S, ∀ i, c.val i = a

theorem probes (hc : Constants S) {D : Set S} (hd : Cut S D) {a : X}
    (ha : a ∈ support D) : ∃ c ∈ D, ∀ i, c.val i = a := by
  obtain ⟨c,hc'⟩ := hc a
  refine ⟨c,(recover hd c).mpr ?_,hc'⟩
  exact ⟨fun i => (hc' i).symm ▸ ha, fun i j _ => (hc' i).trans (hc' j).symm⟩

/-- Multiplicative self-maps under ordinary right-to-left composition. -/
def endos (Y : Type) [Semigroup Y] : Submonoid (Function.End Y) where
  carrier := {f | ∀ u v, f (u*v) = f u * f v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg u v
    change f (g (u*v)) = f (g u) * f (g v)
    rw [hg u v, hf]

theorem band_constants [Semigroup X] (hi : ∀ a : X, a*a = a) :
    Constants (endos X) :=
  fun a => ⟨⟨fun _ => a,fun _ _ => (hi a).symm⟩,fun _ => rfl⟩

end BandTables

#print axioms BandTables.support
#print axioms BandTables.ker
#print axioms BandTables.fits
#print axioms BandTables.test_iff
#print axioms BandTables.recover
#print axioms BandTables.cut_ext
#print axioms BandTables.Constants
#print axioms BandTables.probes
#print axioms BandTables.endos
#print axioms BandTables.band_constants
