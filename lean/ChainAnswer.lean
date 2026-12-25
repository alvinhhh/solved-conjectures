import ChainMove
import Mathlib.Algebra.Group.Equiv.Basic

/-! A faithful representation on the nonempty rank-one maps. -/
namespace ChainSlices
open InnerMatrix

variable {S X : Type} [Monoid S] (M : Family S X) {G H : Graph S}

abbrev Atom := {a : S // OneValue M a}

def restrict (G : Graph S) : Graph (Atom M) :=
  ⟨fun a b => G.rel a.val b.val⟩

theorem oneValue_image (hG : G ∈ Inn S) {a b : S} (e : G.rel a b)
    (ha : OneValue M a) : OneValue M b := by
  have t := transfer M hG
  have h : Part M a a := (part_iff M _ _).mpr ⟨ha,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨v,hv,hb⟩ := t.left e h
  obtain rfl := t.single e hv
  exact ((part_iff M _ _).mp hb).1

theorem restrict_mul (hG : G ∈ Inn S) (H : Graph S) :
    restrict M (G * H) = restrict M G * restrict M H := by
  apply Graph.ext
  funext a b
  apply propext
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨⟨x,oneValue_image M hG h a.2⟩,h,k⟩
  · rintro ⟨x,h,k⟩
    exact ⟨x.val,h,k⟩

theorem restrict_one : restrict M (1 : Graph S) = 1 := by
  apply Graph.ext
  funext a b
  exact propext Subtype.ext_iff.symm

/-- The graph is recovered by checking the transport of all the whole fibres
in both directions. This also covers the empty transformation. -/
theorem recover (hG : G ∈ Inn S) (a b : S) :
    G.rel a b ↔
      (∀ u, Part M a u → ∃ v, G.rel u v ∧ Part M b v) ∧
      (∀ v, Part M b v → ∃ u, G.rel u v ∧ Part M a u) := by
  have t := transfer M hG
  constructor
  · exact fun e => ⟨fun _ => t.left e,fun _ => t.right e⟩
  · rintro ⟨l,r⟩
    obtain ⟨c,hc⟩ := t.total (x := a) fun u p => by
      obtain ⟨v,e,_⟩ := l u p
      exact ⟨v,e⟩
    have eq : c = b := by
      apply part_ext M
      intro v
      constructor
      · intro q
        obtain ⟨u,k,p⟩ := t.right hc q
        obtain ⟨v',j,r'⟩ := l u p
        exact (t.single j k) ▸ r'
      · intro q
        obtain ⟨u,k,p⟩ := r v q
        obtain ⟨v',j,r'⟩ := t.left hc p
        exact (t.single j k) ▸ r'
    exact eq ▸ hc

theorem faithful (hG : G ∈ Inn S) (hH : H ∈ Inn S) :
    restrict M G = restrict M H ↔ G = H := by
  refine ⟨fun he => ?_,congrArg _⟩
  have eq {a b u v : S} (hu : Part M a u) (hv : Part M b v) :
      G.rel u v ↔ H.rel u v := by
    let x : Atom M := ⟨u,((part_iff M _ _).mp hu).1⟩
    let y : Atom M := ⟨v,((part_iff M _ _).mp hv).1⟩
    exact Iff.of_eq (congrArg (fun T : Graph (Atom M) => T.rel x y) he)
  apply Graph.ext
  funext a b
  apply propext
  rw [recover M hG,recover M hH]
  refine and_congr (forall_congr' fun u => ?_) (forall_congr' fun v => ?_)
  · apply forall_congr'
    intro hu
    exact exists_congr fun v => and_congr_left (fun hv => eq hu hv)
  · apply forall_congr'
    intro hv
    exact exists_congr fun u => and_congr_left (fun hu => eq hu hv)

/-- Generated monoid on the smaller carrier. -/
def reduced : Submonoid (Graph (Atom M)) :=
  Submonoid.closure {r | ∃ g h : S, r = restrict M (phi g h)}

theorem range_iff (T : Graph (Atom M)) :
    T ∈ reduced M ↔ ∃ G ∈ Inn S, restrict M G = T := by
  constructor
  · intro h
    induction h using Submonoid.closure_induction with
    | mem r e =>
      obtain ⟨g,k,rfl⟩ := e
      exact ⟨_,Submonoid.subset_closure ⟨g,k,rfl⟩,rfl⟩
    | one => exact ⟨1,(Inn S).one_mem,restrict_one M⟩
    | mul a b _ _ u v =>
      obtain ⟨G,hG,rfl⟩ := u
      obtain ⟨H,hH,rfl⟩ := v
      exact ⟨_,(Inn S).mul_mem hG hH,restrict_mul M hG H⟩
  · rintro ⟨G,hG,rfl⟩
    induction hG using Submonoid.closure_induction with
    | mem r e =>
      obtain ⟨g,k,rfl⟩ := e
      exact Submonoid.subset_closure ⟨g,k,rfl⟩
    | one => exact (restrict_one M).symm ▸ (reduced M).one_mem
    | mul g h hg _ a b =>
      rw [restrict_mul M hg h]
      exact (reduced M).mul_mem a b

theorem rank_one :
    ∃ f : Inn S ≃* reduced M, ∀ r, (f r).val = restrict M r.val := by
  let e : Inn S → reduced M := fun r => ⟨_,(range_iff M _).mpr ⟨_,r.2,rfl⟩⟩
  have inj : Function.Injective e := by
    intro a b h
    exact Subtype.ext ((faithful M a.2 b.2).mp (congrArg Subtype.val h))
  have surj : Function.Surjective e := by
    intro t
    obtain ⟨r,h,k⟩ := (range_iff M t.val).mp t.2
    exact ⟨⟨r,h⟩,Subtype.ext k⟩
  exact ⟨⟨Equiv.ofBijective e ⟨inj,surj⟩,fun a b => Subtype.ext (restrict_mul M a.2 b.val)⟩,
    fun _ => rfl⟩

end ChainSlices

#print axioms ChainSlices.Atom
#print axioms ChainSlices.restrict
#print axioms ChainSlices.oneValue_image
#print axioms ChainSlices.restrict_mul
#print axioms ChainSlices.restrict_one
#print axioms ChainSlices.recover
#print axioms ChainSlices.faithful
#print axioms ChainSlices.reduced
#print axioms ChainSlices.range_iff
#print axioms ChainSlices.rank_one
