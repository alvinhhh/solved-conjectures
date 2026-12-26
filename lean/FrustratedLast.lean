import FrustratedDelete

/-! The possible last cars of a successful word, classified by height and rank. -/
namespace Frustrated

def full (xs : List Nat) (h : Nat) : Prop := ∃ f, Run xs.length xs f h

def allowed (h t r : Nat) : Prop := t ≤ h+1 ∧ r < t

/-- The reserved spot in the larger street. -/
def slot (h t r : Nat) := if t = h+1 then r else t

def extend (xs : List Nat) (h t r : Nat) :=
  r :: xs.map (skip (slot h t r))

theorem full_unique {xs h k} (u : full xs h) (v : full xs k) : h = k := by
  obtain ⟨f,a⟩ := u
  obtain ⟨g,b⟩ := v
  exact (run_unique a b).2

theorem allowed_slot {h t r} (a : allowed h t r) : slot h t r ≤ h := by
  unfold allowed at a
  unfold slot
  split <;> omega

theorem slot_iff {h t r} (a : allowed h t r) : r = slot h t r ↔ t = h+1 := by
  unfold allowed at a
  unfold slot
  split <;> omega

theorem slot_next {h t r} (a : allowed h t r) :
    next (h+1) r (slot h t r) = t := by
  unfold allowed at a
  unfold slot next
  split <;> first | omega | (split <;> omega)

theorem reserved_step {xs f h t r} (u : Run xs.length xs f h) (a : allowed h t r) :
    Step (insertVacancy (slot h t r) f) r (slot h t r) := by
  refine ⟨vacant_at _ _,?_⟩
  by_cases e : r = slot h t r
  · exact Or.inl e
  · have hn : t ≠ h+1 := mt (slot_iff a).mpr e
    have hole : slot h t r = t := ite_eq_right hn
    refine Or.inr ⟨fun hr => e (hr.resolve_right (no_free u rfl _)),hole.symm ▸ a.2,?_⟩
    intro i hi
    exact Nat.le_of_eq (hi.resolve_right (no_free u rfl _))

theorem extend_full {xs h t r} (u : full xs h) (a : allowed h t r) :
    full (extend xs h t r) t := by
  obtain ⟨f,u⟩ := u
  have v := Run.add (lift_run u (allowed_slot a)) (reserved_step u a)
  rw [slot_next a] at v
  unfold full extend
  rw [List.length_cons, List.length_map]
  exact ⟨_,v⟩

theorem full_decompose {xs r t} (u : full (r :: xs) t) :
    ∃ ys h, full ys h ∧ allowed h t r ∧ xs = ys.map (skip (slot h t r)) := by
  obtain ⟨f,u⟩ := u
  have le := last_bound u
  rw [List.length_cons] at u
  cases u with
  | @add _ g k _ p a b =>
    obtain ⟨ys,h,v,he,ek,ph⟩ := lower_run a b.1
    have len : xs.length = ys.length := by rw [he, List.length_map]
    have vf : full ys h := ⟨_, len ▸ v⟩
    by_cases hr : r = p
    · have hh : next k r p = h+1 := by simp [next,hr,ek]
      refine ⟨ys,h,vf,⟨Nat.le_of_eq hh,le⟩,?_⟩
      rw [slot, ite_eq_left hh, hr]
      exact he
    · have hh : next k r p = p := ite_eq_right hr
      have hap : allowed h (next k r p) r := ⟨by omega,le⟩
      refine ⟨ys,h,vf,hap,?_⟩
      rw [hh,slot, ite_eq_right (show p ≠ h+1 by omega)]
      exact he

theorem extension_unique {xs ys h k t r}
    (u : full xs h) (v : full ys k) (a : allowed h t r) (b : allowed k t r)
    (e : xs.map (skip (slot h t r)) = ys.map (skip (slot k t r))) : xs = ys ∧ h = k := by
  obtain ⟨f,u⟩ := u
  obtain ⟨g,v⟩ := v
  have len := congrArg List.length e
  simp only [List.length_map] at len
  have i := lift_run u (allowed_slot a)
  have j := lift_run v (allowed_slot b)
  rw [len,e] at i
  have hk : h = k := Nat.succ.inj (run_unique i j).2
  subst k
  have ce := congrArg (List.map (close (slot h t r))) e
  simp only [List.map_map, Function.comp_def, close_skip] at ce
  change xs.map id = ys.map id at ce
  rw [List.map_id, List.map_id] at ce
  exact ⟨ce,rfl⟩

end Frustrated
