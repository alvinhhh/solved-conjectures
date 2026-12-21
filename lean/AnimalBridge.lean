import AnimalVisits

/-! Bijection with progressive bridges of prescribed semilength and extrema. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

open Walk

variable {p t w : List ℤ} {n K H : ℕ}

theorem Sync.extent_iff (u : Sync p t) :
    extent t K H ↔ covers p (-(K:ℤ)) (K+H+1) := by
  constructor
  · intro h x
    by_cases e : x = 0
    · subst x
      have := u.pzero
      exact iff_of_true (count_pos_iff.mp (by omega)) (by omega)
    have a : x ∈ p ↔ -(K:ℤ) ≤ edgeOf x ∧ edgeOf x ≤ H := by
      rw [← h,u.seen,edge_right e]
    rw [a]
    unfold edgeOf
    split <;> omega
  · intro h z
    rw [u.seen,h]
    unfold dst
    split <;> omega

def boot : List ℤ := [1,0,1,0]

/-- The first three steps are U, D, U. The rest of the walk lists
destinations, ending at 0. Its extremes are -K and H+1. -/
abbrev Bridges (n K H : ℕ) := Tail (sites (K+H+1) K K) boot (2*n+1)

theorem ends_sites :
    ends (sites (K+H+1) K K) p ↔
    covers p (-(K:ℤ)) (K+H+1) ∧ p.headD 0 = 0 := by
  constructor
  · rintro ⟨l,r,h,rfl,rfl,e⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,e⟩
    exact ⟨_,_,h,rfl,rfl,by omega⟩

theorem boot_ok : legal [0] [1,0,1] := by
  unfold legal
  simp [legal,adjacent,allowed]

theorem prelude (h : access [] w) (a : w.length = n+2) :
    ∃ t, w = 0::0::t := by
  match w with
  | [] => simp at a
  | [_] => simp at a
  | y::z::t =>
    have f := h.1
    obtain rfl : y = 0 := by simpa [permit] using f
    have g := h.2.1
    simp only [permit,count_cons,count_nil,beq_iff_eq] at g
    have eq : z = 0 := by split_ifs at g <;> omega
    exact ⟨t,by rw [eq]⟩

theorem reverse_extent :
    extent (0::0::t) K H ↔ extent (t.reverse++[0,0]) K H := by
  simp only [extent,mem_cons,mem_append,mem_reverse]
  constructor <;> intro h y <;> rw [← h y] <;> tauto

theorem prefix_ok :
    access [] (0::0::t) ∧ chain 0 (0::0::t) ↔ access [0,0] t ∧ chain 1 t := by
  constructor
  · exact fun a => ⟨a.1.2.2,a.2.2.2⟩
  · exact fun a => ⟨⟨.inl rfl,.inl rfl,a.1⟩,
      ⟨can_src 0,by unfold can dst; decide,a.2⟩⟩

theorem bridge_closed (b : Bridges n K H) : Closed 1 b.val :=
  Closed.of_return b.property.2.1 (ends_sites.mp b.property.2.2).2

def edgeWord (b : Bridges n K H) : Words (n+2) K H := by
  have c := bridge_closed b
  obtain ⟨e,u⟩ := c.transfer start_sync rfl
  have a := b.property.2.1
  obtain ⟨h,g⟩ := (prefix_ok (t := outward 1 b.val)).mpr ⟨e.mp a,c.path⟩
  have hv := (ends_sites.mp b.property.2.2).1
  have l := c.length
  have v := b.property.1
  exact ⟨0::0::outward 1 b.val,by simp only [length_cons]; omega,h,g,
    reverse_extent.mpr ((u a).extent_iff.mpr hv)⟩

theorem edgeWord_bijective (n K H : ℕ) :
    Function.Bijective (edgeWord (n := n) (K := K) (H := H)) := by
  constructor
  · intro a b eq
    have g := congrArg Subtype.val eq
    change 0 :: 0 :: outward 1 a.val = 0 :: 0 :: outward 1 b.val at g
    exact Subtype.ext ((bridge_closed a).unique (bridge_closed b) (cons.inj (cons.inj g).2).2)
  · rintro ⟨w,len,h,c,d⟩
    obtain ⟨t,rfl⟩ := prelude h len
    obtain ⟨a,j⟩ := prefix_ok.mp ⟨h,c⟩
    obtain ⟨b,bh,rfl⟩ := closed_exists j
    obtain ⟨e,u⟩ := bh.transfer start_sync rfl
    have leg := e.mpr a
    have g := (u leg).extent_iff.mp (reverse_extent.mp d)
    have m : b.length = 2*n+1 := by
      rw [bh.length]
      simp only [length_cons] at len
      omega
    exact ⟨⟨b,m,leg,ends_sites.mpr ⟨g,bh.ends_zero rfl⟩⟩,rfl⟩

/-- Full acute animals with n+2 sites, including one-sided animals.
All equivalences preserve the two outer rows separately. -/
noncomputable def animalBridge (n K H : ℕ) : Shapes (n+2) K H ≃ Bridges n K H :=
  (Equiv.ofBijective read (read_bijective (n+2) K H)).trans
    (Equiv.ofBijective edgeWord (edgeWord_bijective n K H)).symm

instance finite_shapes (n K H : ℕ) : Finite (Shapes (n+2) K H) :=
  Finite.of_equiv _ (animalBridge n K H).symm

theorem same_word (a : Shapes (n+2) K H) :
    edgeWord (animalBridge n K H a) = read a :=
  (Equiv.ofBijective edgeWord (edgeWord_bijective n K H)).apply_symm_apply _

theorem same_profile (a : Shapes (n+2) K H) (y : ℤ) :
    (a.val.filter (fun p => p.2 = y)).card =
      (0::0::outward 1 (animalBridge n K H a).val).count y := by
  obtain ⟨l,e,u,_,g⟩ := read_spec a
  change _ = (edgeWord (animalBridge n K H a)).val.count y
  rw [same_word,← g,← e,labels,count_eq_countP,countP_map,countP_eq_length_filter]
  rw [← toFinset_card_of_nodup (u.order.nodup.filter _),toFinset_filter]
  simp

end DirectedAnimals.Acute
