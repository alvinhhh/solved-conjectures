import FreshSeeds

noncomputable section
namespace ThreeCenters.Fresh

abbrev voter (b : Bool) (p : ℕ) := fan b (.fixed p)
def warm := [Site.pin 0, voter false 0, voter true 0]
def first := [voter false 1, voter true 1, voter false 2]
def second := [voter true 2, voter false 3, voter true 3]
def both := first ++ second

variable {m e N i c : ℕ} {A : ℝ} {V : Crowd} {y : Site}

theorem warm_good (m e : ℕ) : good m e warm := by
  simp [warm,voter,fan,entry,Group.valid]

theorem first_good (m e : ℕ) : good m e first := by
  simp [first,voter,fan,entry,Group.valid]

theorem second_good (m e : ℕ) : good m e second := by
  simp [second,voter,fan,entry,Group.valid]

theorem warm_zero (m e : ℕ) (hy : allowed m e y) :
    ∀ x ∈ warm, ¬ prefers m (team e (start m)) y x := by
  intro x hx h
  simp only [warm,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact selected (C:=team e (start m))
      (initial_mem.mpr (.inl ⟨0,Nat.zero_le e,rfl⟩)) h
  · exact fixed_zero rfl hy h
  · exact fixed_zero rfl hy h

theorem in_both {x : Site} (h : x ∈ both) :
    ∃ b p, p < 4 ∧ x = voter b p := by
  simp only [both,List.mem_append,first,second,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl)|(rfl|rfl|rfl)
  all_goals refine ⟨_,_,?_,rfl⟩; decide

theorem early (e m : ℕ) (l : List Site) (hs : l ⊆ both)
    {x : Site} (hx : x ∈ l) (hy : allowed m e y)
    (hp : prefers m (team e (start m)) y x) :
    weight (prefers m (team e (start m)) y) first ≤ 2 ∧
    weight (prefers m (team e (start m)) y) both ≤ 3 := by
  obtain ⟨b,p,lt,rfl⟩ := in_both (hs hx)
  obtain ⟨i,_,rfl⟩ := fixed_site lt hy hp
  let P := prefers m (team e (start m)) (z b i)
  have hm (a : Bool) (j : ℕ) (hj : j < 4) (h : a ≠ b) : mark (P (voter a j)) = 0 :=
    mark_zero (across (x:=.fan (.fixed j)) hj h)
  have h1 := mark_le (P (voter false 1))
  have h2 := mark_le (P (voter false 2))
  have h3 := mark_le (P (voter false 3))
  have k1 := mark_le (P (voter true 1))
  have k2 := mark_le (P (voter true 2))
  have k3 := mark_le (P (voter true 3))
  change weight P first ≤ 2 ∧ weight P both ≤ 3
  simp only [both,weight_append,first,second,weight]
  cases b
  · rw [hm true 1 (by decide) (by decide),hm true 2 (by decide) (by decide),
      hm true 3 (by decide) (by decide)]
    omega
  · rw [hm false 1 (by decide) (by decide),hm false 2 (by decide) (by decide),
      hm false 3 (by decide) (by decide)]
    omega

def record (e c i : ℕ) (V : Crowd) := ∀ P,
  tally V P = tally (seeds e) P + (c+2*i)*weight P (refill e) +
    c * weight P warm + i * weight P both

structure Prep (m e N : ℕ) (A : ℝ) (c i : ℕ) (V : Crowd) : Prop where
  live : safe m e N A V (team e (start m))
  size : V.card = (e+3)*(1+c+2*i)
  data : record e c i V

theorem Prep.seed (h : safe m e N A (seeds e) (team e (start m))) :
    Prep m e N A 0 0 (seeds e) := by
  refine ⟨h,by simpa using seeds_size e,?_⟩
  intro P
  simp

theorem Prep.warm_step (p : Prep m e N A c 0 V) (space : (e+3)*(1+c+1) ≤ N) :
    ∃ W, Prep m e N A (c+1) 0 W := by
  have g := warm_good m e
  have h : calm m (1+c+2*0+1) (team e (start m)) V warm e :=
    fun y hy x hx hp => (warm_zero m e hy x hx hp).elim
  refine ⟨_,p.live.triple (team_filled _ _) p.size space g (by decide) h,?_,?_⟩
  · rw [p.live.1.size (good_append.mpr ⟨refill_good,g⟩),p.size,List.length_append,
        refill_size,show warm.length = 3 from rfl]
    simp only [Nat.mul_zero,Nat.add_zero,← Nat.add_assoc,Nat.mul_succ]
  · intro P
    rw [p.live.1.total (good_append.mpr ⟨refill_good,g⟩),p.data,weight_append]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_mul,Nat.succ_mul]
    omega

theorem Prep.support (p : Prep m e N A c i V) (hy : allowed m e y) :
    Fresh.support m (team e (start m)) y V =
      i * weight (prefers m (team e (start m)) y) both := by
  rw [Fresh.support,p.data,weight_zero (warm_zero m e hy),pad_empty]
  have hz := seeds_support m e y
  unfold Fresh.support at hz
  simp [hz]

theorem Prep.pair (p : Prep m e N A c i V) (lt : i < c)
    (space : (e+3)*(1+c+2*(i+1)) ≤ N) :
    ∃ W, Prep m e N A c (i+1) W := by
  let q := 1+c+2*i
  have hh : (e+3)*(q+1+1) ≤ N := by
    rw [show q+1+1 = 1+c+2*(i+1) by unfold q; omega]; exact space
  have hl := (Nat.mul_le_mul_left (e+3) (Nat.le_succ (q+1))).trans hh
  have g := first_good m e
  have f := second_good m e
  have h := good_append.mpr ⟨refill_good,g⟩
  have j := good_append.mpr ⟨refill_good,f⟩
  have calm₁ : calm m (q+1) (team e (start m)) V first e := by
    intro y hy x hx hp
    obtain ⟨a,b⟩ := early e m first (fun _ h => List.mem_append_left _ h) hx hy hp
    have cap := Nat.mul_le_mul_left i b
    rw [p.support hy]
    unfold q; omega
  let U := grow V (refill e ++ first)
  have u : safe m e N A U (team e (start m)) :=
    p.live.triple (team_filled _ _) p.size hl g (by decide) calm₁
  have su : U.card = (e+3)*(q+1) := by
    unfold U
    rw [p.live.1.size h,p.size,List.length_append,refill_size,
      show first.length = 3 from rfl,Nat.mul_succ _ q]
  have calm₂ : calm m (q+1+1) (team e (start m)) U second e := by
    intro y hy x hx hp
    have b := (early e m second (fun _ h => List.mem_append_right _ h) hx hy hp).2
    have cap := Nat.mul_le_mul_left i b
    have eq := p.support hy
    unfold U Fresh.support
    rw [p.live.1.total h,weight_append,pad_empty]
    unfold Fresh.support at eq
    rw [eq]
    unfold both at *
    rw [weight_append] at b cap ⊢
    unfold q; omega
  refine ⟨_,u.triple (team_filled _ _) su hh f (by decide) calm₂,?_,?_⟩
  · rw [u.1.size j,su,List.length_append,refill_size,show second.length = 3 from rfl,
      show 1+c+2*(i+1) = q+1+1 by unfold q; omega, Nat.mul_succ _ (q+1)]
  · intro P
    rw [u.1.total j]
    unfold U
    rw [p.live.1.total h,p.data,weight_append,weight_append,both,weight_append]
    ring

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.voter
#print axioms ThreeCenters.Fresh.warm
#print axioms ThreeCenters.Fresh.first
#print axioms ThreeCenters.Fresh.second
#print axioms ThreeCenters.Fresh.both
#print axioms ThreeCenters.Fresh.warm_good
#print axioms ThreeCenters.Fresh.first_good
#print axioms ThreeCenters.Fresh.second_good
#print axioms ThreeCenters.Fresh.warm_zero
#print axioms ThreeCenters.Fresh.in_both
#print axioms ThreeCenters.Fresh.early
#print axioms ThreeCenters.Fresh.record
#print axioms ThreeCenters.Fresh.Prep
#print axioms ThreeCenters.Fresh.Prep.seed
#print axioms ThreeCenters.Fresh.Prep.warm_step
#print axioms ThreeCenters.Fresh.Prep.support
#print axioms ThreeCenters.Fresh.Prep.pair
