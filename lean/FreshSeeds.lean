import FreshEnd

noncomputable section
namespace ThreeCenters.Fresh
open Finset
open scoped Classical

def initial (e : ℕ) := team e (start 0)
def seeds (e : ℕ) := (initial e).image (fun x => (x,0))

variable {m e N : ℕ} {A : ℝ} {y : Site} {V : Crowd}

theorem team_start (e m : ℕ) : team e (start m) = initial e := rfl

theorem initial_size (e : ℕ) : (initial e).card = e+3 := by
  rw [initial,team,lift_card]
  rfl

theorem seeds_size (e : ℕ) : (seeds e).card = e+3 := by
  rw [seeds,card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).1),initial_size]

theorem initial_mem : y ∈ initial e ↔
    (∃ i, i ≤ e ∧ y = .pin i) ∨ ∃ b, y = z b 0 := by
  have he : initial e = {Site.pin 0,z false 0,z true 0} ∪ pads e := by
    simp [initial,team,lift,start,Position.trio,Position.current,Position.extra,tag]
  rw [he,mem_union,pads_mem,mem_insert,mem_insert,mem_singleton]
  constructor
  · rintro ((rfl|rfl|rfl)|⟨i,_,hi,rfl⟩)
    · exact .inl ⟨0,Nat.zero_le _,rfl⟩
    · exact .inr ⟨false,rfl⟩
    · exact .inr ⟨true,rfl⟩
    · exact .inl ⟨_,hi,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨b,rfl⟩)
    · by_cases h : i = 0
      · exact .inl (.inl (by rw [h]))
      · exact .inr ⟨i,by omega,hi,rfl⟩
    · cases b <;> simp

theorem seeds_mem {v : Person} : v ∈ seeds e ↔ v.1 ∈ initial e ∧ v.2 = 0 := by
  rcases v with ⟨x,n⟩
  simp [seeds,eq_comm,and_comm]

theorem seeds_regular (m e : ℕ) : regular m e (seeds e) := by
  intro v hv
  obtain ⟨hi,hh⟩ := seeds_mem.mp hv
  refine ⟨?_,by omega,?_,fun _ _ _ => hh⟩
  · rcases initial_mem.mp hi with ⟨i,h,he⟩|⟨b,he⟩
    · rw [he]; exact h
    · rw [he]; exact Nat.zero_le m
  · intro b g he
    rw [he] at hi
    simp [initial_mem,z] at hi

theorem seeds_legal (m e : ℕ) : ∀ v ∈ seeds e, legal m e (capacity m e) v := by
  intro v hv
  exact ⟨(seeds_regular m e v hv).1,by rw [(seeds_mem.mp hv).2]; omega⟩

theorem allowed_legal {m e N : ℕ} (hy : allowed m e y) : legal m e N (y,0) := by
  refine ⟨?_,Nat.zero_le _⟩
  cases y with
  | pin => exact hy
  | side b x => cases x <;> simp_all [valid,allowed,Node.valid]

theorem single_test {P : Site → Prop} (hy : y ∈ initial e)
    (only : ∀ z ∈ initial e, P z → z = y) : tally (seeds e) P = mark (P y) := by
  by_cases h : P y
  · rw [mark_one h,tally]
    have eq : ((seeds e).filter fun v => P v.1) = {(y,0)} := by
      ext v
      rw [mem_filter,mem_singleton,seeds_mem]
      constructor
      · rintro ⟨⟨a,b⟩,c⟩; exact Prod.ext (only _ a c) b
      · rintro rfl; exact ⟨⟨hy,rfl⟩,h⟩
    rw [eq,card_singleton]
  · rw [mark_zero h,tally,card_eq_zero,eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    exact h ((only _ (seeds_mem.mp hv).1 hp) ▸ hp)

theorem seeds_pin {i : ℕ} (hi : i ≤ e) : tally (seeds e) (atPin i) = 1 := by
  rw [single_test (P:=atPin i) (y:=.pin i) (initial_mem.mpr (.inl ⟨i,hi,rfl⟩)) (fun _ _ h => h)]
  exact mark_one rfl

theorem seeds_slice (e : ℕ) (b : Bool) (P : Node → Prop) :
    tally (seeds e) (slice b P) = mark (P (.z 0)) := by
  rw [single_test (y:=z b 0) (initial_mem.mpr (.inr ⟨b,rfl⟩))]
  · simp [slice]
  · intro x hx hp
    rcases initial_mem.mp hx with ⟨i,_,rfl⟩|⟨c,rfl⟩
    · exact False.elim hp
    · rw [show c = b from hp.1]

theorem seeds_support (m e : ℕ) (y : Site) :
    support m (team e (start m)) y (seeds e) = 0 := by
  unfold support tally
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  exact selected (C:=team e (start m)) (seeds_mem.mp hv).1 hp

theorem initial_forced {C : Panel} (hc : panel m e C) (h : ¬blocked m e A C (seeds e)) :
    C = initial e := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [hc.1,initial_size])
  intro y hy
  by_contra hn
  have eligible : allowed m e y := by
    rcases initial_mem.mp hy with ⟨i,hi,rfl⟩|⟨b,rfl⟩
    · exact hi
    · exact Nat.zero_le m
  apply h
  refine ⟨y,eligible,?_⟩
  rw [quota_exact (q:=1) (by rw [seeds_size,Nat.mul_one])]
  apply card_pos.mpr
  refine ⟨(y,0),mem_filter.mpr ⟨seeds_mem.mpr ⟨hy,rfl⟩,?_⟩⟩
  intro z hz
  have ne : (y,0) ≠ (z,0) := fun he => hn ((Prod.mk.inj he).1.symm ▸ hz)
  have hh : 0 < cost m (y,0) z :=
    Nat.pos_of_ne_zero (mt (dist_zero (N:=0) (allowed_legal eligible)
      (allowed_legal (hc.2 z hz))).mp ne)
  have dz : cost m (y,0) y = 0 := by simp [cost,dist]
  rw [dz,Nat.cast_zero,mul_zero]
  exact Nat.cast_pos.mpr hh

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.initial
#print axioms ThreeCenters.Fresh.seeds
#print axioms ThreeCenters.Fresh.team_start
#print axioms ThreeCenters.Fresh.initial_size
#print axioms ThreeCenters.Fresh.seeds_size
#print axioms ThreeCenters.Fresh.initial_mem
#print axioms ThreeCenters.Fresh.seeds_mem
#print axioms ThreeCenters.Fresh.seeds_regular
#print axioms ThreeCenters.Fresh.seeds_legal
#print axioms ThreeCenters.Fresh.allowed_legal
#print axioms ThreeCenters.Fresh.single_test
#print axioms ThreeCenters.Fresh.seeds_pin
#print axioms ThreeCenters.Fresh.seeds_slice
#print axioms ThreeCenters.Fresh.seeds_support
#print axioms ThreeCenters.Fresh.initial_forced
