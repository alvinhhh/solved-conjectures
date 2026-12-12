import FreshPrepare

noncomputable section
namespace ThreeCenters.Fresh
open Finset

variable {m e N : ℕ} {V : Crowd} {A : ℝ}

theorem finish_preparation (p : Prep m e N A (multiplicity m) (multiplicity m) V) :
    Counts e (start m) V := by
  have ht : (start m).turn = 0 := rfl
  constructor
  · rw [p.size,ht,quotaAt]; congr 1; omega
  · intro i hi he
    have hn : i ≠ 0 := by omega
    rw [p.data,seeds_pin he,refill_at,ite_eq_left ⟨hi,he⟩,ht,quotaAt]
    simp [warm,both,first,second,weight,atPin,voter,fan,Ne.symm hn]; omega
  · rw [p.data,seeds_pin (i:=0) (by omega),refill_at,ht]
    simp [warm,both,first,second,weight,atPin,voter,fan]; omega
  intro b
  rw [ht]
  refine ⟨[],[],⟨rfl,by simp⟩,⟨rfl,by simp⟩,?_⟩
  intro P
  rw [p.data,seeds_slice,refill_slice]
  cases b <;>
    simp [warm,both,first,second,weight,voter,fan,slice,ledger,total,four,fixedTest] <;> ring

theorem assemble (h : safe m e (capacity m e) A (seeds e) (team e (start m))) :
    ∃ V, Counts e (start m) V ∧ safe m e (capacity m e) A V (team e (start m)) := by
  let c := multiplicity m
  have room (a i : ℕ) (ha : a ≤ c) (hi : i ≤ c) :
      (e+3)*(1+a+2*i) ≤ capacity m e := by
    apply Nat.mul_le_mul_left
    unfold quotaAt
    unfold c at *
    omega
  have firstRound (a : ℕ) (ha : a ≤ c) :
      ∃ W, Prep m e (capacity m e) A a 0 W := by
    induction a with
    | zero => exact ⟨_,Prep.seed h⟩
    | succ a ih =>
      obtain ⟨W,p⟩ := ih (by omega)
      apply p.warm_step
      simpa [Nat.add_assoc] using room (a+1) 0 ha (Nat.zero_le _)
  have rest (i : ℕ) (hi : i ≤ c) : ∃ W, Prep m e (capacity m e) A c i W := by
    induction i with
    | zero => exact firstRound c le_rfl
    | succ i ih =>
      obtain ⟨W,p⟩ := ih (by omega)
      exact p.pair hi (room c _ le_rfl hi)
  obtain ⟨W,p⟩ := rest c le_rfl
  exact ⟨W,finish_preparation p,p.live⟩

theorem fresh_game (e : ℕ) (g : gap m A) (C : Panel) (hc : panel m e C) :
    Loss m e (capacity m e) A (seeds e) C := by
  by_contra hn
  have hbad : ¬ blocked m e A C (seeds e) := fun hb => hn (.bad hb)
  have he := initial_forced hc hbad
  rw [he] at hn
  obtain ⟨V,d,live⟩ := assemble (m:=m) (A:=A) (e:=e) ⟨seeds_regular m e,hn⟩
  have hs : sound (start m) := by simp [sound,start]
  exact cannot_survive g hs d live

theorem initial_panel (m e : ℕ) : panel m e (initial e) := by
  refine ⟨initial_size e,?_⟩
  intro y hy
  rcases initial_mem.mp hy with ⟨i,hi,rfl⟩|⟨b,rfl⟩
  · exact hi
  · exact Nat.zero_le m

/-- A fixed finite metric for each approximation and each center budget.
The legal voters form a finite set. Distinct arrivals and a unique fresh
proposal are enforced by the constructors of Loss. -/
theorem fresh_exact (k : ℕ) (hk : 3 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ m e N : ℕ, 0 < m ∧ e+3 = k ∧
      Set.Finite {v : Person | legal m e N v} ∧
      (∀ y, allowed m e y → legal m e N (y,0)) ∧
      (∀ v w, legal m e N v → legal m e N w → (dist m v w = 0 ↔ v = w)) ∧
      (∀ v w, dist m v w = dist m w v) ∧
      (∀ v w u, legal m e N v → legal m e N w → legal m e N u →
        dist m v u ≤ dist m v w + dist m w u) ∧
      (seeds e).card = k ∧ (∀ v ∈ seeds e, legal m e N v) ∧ panel m e (initial e) ∧
      ∀ C, panel m e C → Loss m e N A (seeds e) C := by
  obtain ⟨m,hm,g⟩ := big_gap hA
  let e := k-3
  have he : e+3 = k := by unfold e; omega
  exact ⟨m,e,capacity m e,hm,he,legal_finite _ _ _,fun _ h => allowed_legal h,
    fun _ _ hv hw => dist_zero hv hw,dist_symm m,fun _ _ _ hv hw hu => dist_tri hv hw hu,
    (seeds_size e).trans he,seeds_legal _ _,initial_panel _ _,fresh_game _ g⟩

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.finish_preparation
#print axioms ThreeCenters.Fresh.assemble
#print axioms ThreeCenters.Fresh.fresh_game
#print axioms ThreeCenters.Fresh.initial_panel
#print axioms ThreeCenters.Fresh.fresh_exact
