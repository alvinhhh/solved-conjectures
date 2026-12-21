import AnimalCrossings
import AnimalWords

/-! Synchronize earlier visits to vertices with earlier steps outward along edges. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

open Walk

def farther (z : ℤ) := if 0 ≤ z then z+1 else z-1

/-- The two histories are in reverse order. At a frontier vertex all arrivals
have crossed the inner edge away from zero. -/
structure Sync (p t : List ℤ) : Prop where
  pzero : 2 ≤ p.count 0
  tzero : 2 ≤ t.count 0
  seen : ∀ z, z ∈ t ↔ dst z ∈ p
  prior : ∀ z ∈ t, src z ∈ p
  border : ∀ z, farther z ∉ t → p.count (dst z) = t.count z
  past : ∀ z ∈ t, permit t z

variable {x y z : ℤ} {p t w : List ℤ}

theorem farther_src (z : ℤ) : src (farther z) = dst z := by
  unfold src farther dst
  split_ifs <;> omega

theorem step_farther (e : dst y = src z) : farther y = z := by
  unfold dst src at e
  unfold farther
  split_ifs at * <;> omega

theorem permit.more (u : permit t y) (z : ℤ) : permit (z::t) y := by
  unfold permit at *
  rw [count_cons,count_cons]
  omega

theorem Sync.here (u : Sync p t) : p.headD 0 ∈ p := by
  have v := u.pzero
  cases p with
  | nil => simp at v
  | cons => exact mem_cons_self

theorem Sync.further (u : Sync p t) (e : z ∉ t) : farther z ∉ t := by
  intro v
  exact e ((u.seen z).mpr (farther_src z ▸ u.prior _ v))

theorem Sync.allowed_out (u : Sync p t) (z : ℤ) :
    allowed p (dst z) ↔ permit t z := by
  by_cases v : z ∈ t
  · exact iff_of_true (.inl ((u.seen z).mp v)) (u.past _ v)
  have h : dst z ∉ p := (u.seen z).not.mp v
  have a := u.further v
  have b := count_eq_zero_of_not_mem a
  have c := count_eq_zero_of_not_mem ((u.seen _).not.mp a)
  have g := u.pzero
  have f := u.tzero
  rw [allowed,permit]
  rcases lt_trichotomy z 0 with neg|rfl|pos
  · rw [show dst z=z by unfold dst; split <;> omega] at h ⊢
    rw [show farther z=z-1 by unfold farther; split <;> omega] at b c
    rw [show dst (z-1) = z-1 by unfold dst; split <;> omega] at c
    by_cases e : z = -1
    · subst z; simp at *; omega
    have eq := u.border (z+1) (by
      rw [show farther (z+1) = z by unfold farther; split <;> omega]; exact v)
    rw [show dst (z+1) = z+1 by unfold dst; split <;> omega] at eq
    simp only [h,false_or]
    omega
  · exact iff_of_true (.inr (.inr (.inl rfl))) (.inl rfl)
  · rw [show dst z=z+1 by unfold dst; split <;> omega] at h ⊢
    rw [show farther z=z+1 by unfold farther; split <;> omega] at b c
    rw [show dst (z+1) = z+1+1 by unfold dst; split <;> omega] at c
    have eq := u.border (z-1) (by
      rw [show farther (z-1) = z by unfold farther; split <;> omega]; exact v)
    rw [show dst (z-1) = z by unfold dst; split <;> omega] at eq
    rw [add_sub_cancel_right]
    simp only [h,false_or]
    omega

theorem Sync.go (u : Sync p t) (f : p.headD 0 = src z) (b : permit t z) :
    Sync (dst z::p) (z::t) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [count_cons]
    exact le_trans u.pzero (Nat.le_add_right _ _)
  · rw [count_cons]
    exact le_trans u.tzero (Nat.le_add_right _ _)
  · intro y
    simp only [mem_cons,u.seen]
    exact or_congr ⟨fun e => congrArg dst e,dst_inj⟩ Iff.rfl
  · intro y hy
    rcases mem_cons.mp hy with rfl|h
    · exact mem_cons_of_mem _ (f ▸ u.here)
    · exact mem_cons_of_mem _ (u.prior y h)
  · intro y hy
    have a := u.border y (fun e => hy (mem_cons_of_mem _ e))
    by_cases e : z = y
    · subst z
      rw [count_cons_self,count_cons_self,a]
    · rw [count_cons_of_ne (mt dst_inj e),count_cons_of_ne e,a]
  · intro y hy
    rcases mem_cons.mp hy with rfl|h
    · exact b.more _
    · exact (u.past _ h).more _

theorem Sync.retreat (u : Sync p t) (f : p.headD 0 = dst z) :
    allowed p (src z) ∧ Sync (src z::p) t := by
  have v := (u.seen z).mpr (f ▸ u.here)
  have a := u.prior _ v
  refine ⟨.inl a,?_,u.tzero,?_,fun y g => mem_cons_of_mem _ (u.prior _ g),
    ?_,u.past⟩
  · rw [count_cons]
    exact le_trans u.pzero (Nat.le_add_right _ _)
  · intro y
    rw [mem_cons,u.seen]
    exact ⟨.inr,fun g => g.elim (fun e => e.symm ▸ a) id⟩
  · intro y hy
    have e : src z ≠ dst y := fun h => hy ((step_farther h.symm).symm ▸ v)
    rw [count_cons_of_ne e,u.border y hy]

theorem Closed.transfer (c : Closed x w) (u : Sync p t) (f : p.headD 0 = x) :
    (legal p w ↔ access t (outward x w)) ∧
    (legal p w → Sync (w.reverse++p) ((outward x w).reverse++t)) := by
  induction c generalizing p t with
  | nil => exact ⟨Iff.rfl,fun _ => u⟩
  | out z h ih =>
    rw [outward_out,legal,access,f,reverse_cons,reverse_cons,
      append_assoc,append_assoc,singleton_append,singleton_append]
    have a := u.allowed_out z
    constructor
    · constructor
      · rintro ⟨_,v,b⟩
        exact ⟨a.mp v,(ih (u.go f (a.mp v)) rfl).1.mp b⟩
      · rintro ⟨v,b⟩
        exact ⟨adj_out z,a.mpr v,(ih (u.go f v) rfl).1.mpr b⟩
    · rintro ⟨_,v,b⟩
      exact (ih (u.go f (a.mp v)) rfl).2 b
  | back z h ih =>
    rw [outward_back,legal,f,reverse_cons,append_assoc,singleton_append]
    obtain ⟨a,b⟩ := u.retreat f
    obtain ⟨e,g⟩ := ih b rfl
    exact ⟨⟨fun s => e.mp s.2.2,fun v => ⟨adj_back z,a,e.mpr v⟩⟩,
      fun s => g s.2.2⟩

theorem start_sync : Sync [1,0,1,0] [0,0] := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  · intro z
    simp only [mem_cons,not_mem_nil,or_false]
    unfold dst
    split <;> omega
  · intro z h
    obtain rfl : z = 0 := by simpa using h
    simp [src]
  · intro z _
    by_cases e : z = 0
    · subst z; decide
    have f : dst z ≠ 1 := by unfold dst; split <;> omega
    rw [count_eq_zero_of_not_mem (by simp [dst_ne,f] : dst z ∉ ([1,0,1,0] : List ℤ)),
      count_eq_zero_of_not_mem (by simp [e] : z ∉ ([0,0] : List ℤ))]
  · intro z h
    exact .inl (by simpa using h)

end DirectedAnimals.Acute
