import FreshTeams

noncomputable section
open Finset
namespace ThreeCenters.Fresh
variable {m e : ℕ} {s : Position m} {b : Bool} {i : ℕ} {x : Node} {y : Site}

def localD (m : ℕ) (x : Node) (i : ℕ) :=
  if x = .z i then 0 else edge m x (.z i)

theorem on_side (m : ℕ) (b : Bool) (x : Node) (i : ℕ) :
    baseDist m (.side b x) (z b i) = localD m x i := by
  simp [baseDist,z,block,localD]

@[simp] theorem on_fan (m : ℕ) (b : Bool) (g : Group) (i : ℕ) :
    baseDist m (fan b g) (z b i) = fare m i g := by
  simp [fan,on_side,localD,edge]

@[simp] theorem at_goal (m : ℕ) (b : Bool) (g : Group) :
    baseDist m (fan b g) (origin b) = home m g := by
  simp [fan,origin,baseDist,block,edge]

theorem local_lt (hx : x.valid m) (hi : i ≤ m) : localD m x i < apart m := by
  unfold localD
  split
  · exact apart_pos _
  · exact edge_le hx (show Node.valid m (.z i) from hi)

@[simp] theorem at_seed (m i : ℕ) :
    localD m (.z 0) i = if i = 0 then 0 else unitD m * rad i := by
  simp [localD,edge,Node.height,show max (rad 0) (rad i) = rad i by unfold rad; omega,eq_comm]

theorem outside (m : ℕ) (x : Node) (hy : ∀ v, y ≠ .side b v) :
    baseDist m (.side b x) y = apart m := by
  cases y with
  | pin => simp [baseDist,block]
  | side a v =>
    have ne : b ≠ a := by rintro rfl; exact hy v rfl
    simp [baseDist,block,ne]

theorem stays_local (hx : x.valid m) (hp : prefers m (team e s) y (.side b x)) :
    ∃ v, y = .side b v := by
  by_contra! h
  have le := hp _ (is_current s e b)
  rw [outside m x h,on_side] at le
  exact (local_lt hx (s.bound b)).not_ge le.le

theorem pin_only {i : ℕ} (hp : prefers m (team e s) y (.pin i)) : y = .pin i := by
  by_contra h
  have k := hp _ (is_current s e false)
  simp [baseDist,block,z,Ne.symm h] at k

theorem auxiliary_only {j : ℕ} {g : Group}
    (hv : g.valid m) (hy : allowed m e y)
    (ho : fare m j g ≤ home m g) (hj : z b j ∈ team e s)
    (hp : prefers m (team e s) y (fan b g)) :
    ∃ i, i ≤ m ∧ y = z b i ∧ fare m i g < fare m j g := by
  obtain ⟨u,rfl⟩ := stays_local (x:=.fan g) hv hp
  have h := hp _ hj
  cases u with
  | fan => exact False.elim hy
  | goal =>
    change baseDist m (fan b g) (origin b) < _ at h
    rw [at_goal,on_fan] at h
    exact (ho.not_gt h).elim
  | z i =>
    refine ⟨i,hy,rfl,?_⟩
    simpa only [on_fan] using (show baseDist m (fan b g) (z b i) < _ from h)

theorem prefer_iff (hx : x.valid m) (hi : i ≤ m) :
    prefers m (team e s) (z b i) (.side b x) ↔
    localD m x i < localD m x (s.progress b) ∧ localD m x i < localD m x (anchor s b) := by
  constructor
  · intro h
    simpa only [on_side] using And.intro (h _ (is_current s e b)) (h _ (is_anchor s e b))
  · rintro ⟨h,h'⟩ y hy
    rw [on_side]
    by_cases hl : ∃ u, y = .side b u
    · obtain ⟨u,rfl⟩ := hl
      rcases team_local hy with rfl|rfl
      · simpa only [on_side] using h
      · simpa only [on_side] using h'
    push Not at hl
    rw [outside m x hl]
    exact local_lt hx hi

theorem fixed_zero {p : ℕ} (hp : p = 0)
    (hy : allowed m e y) (h : prefers m (team e (start m)) y (fan b (.fixed p))) : False := by
  subst p
  have hz : z b 0 ∈ team e (start m) := is_current _ _ _
  obtain ⟨i,_,_,hi⟩ := auxiliary_only (g:=.fixed 0) (by exact Nat.zero_lt_succ 3) hy
    (by rw [fare,home,mul_le_iff]; decide) hz h
  rw [fare,fare,mul_lt_iff] at hi
  simp [core,phase,rad] at hi
  omega

theorem fixed_site {p : ℕ} (hp : p < 4) (hy : allowed m e y)
    (h : prefers m (team e (start m)) y (fan b (.fixed p))) :
    ∃ i, i ≤ m ∧ y = z b i := by
  have hz : z b 0 ∈ team e (start m) := is_current _ _ _
  obtain ⟨i,h1,h2,_⟩ := auxiliary_only (g:=.fixed p) hp hy
    (by rw [fare,home,mul_le_iff]; unfold core phase rad; split <;> omega) hz h
  exact ⟨i,h1,h2⟩

theorem batch_later {p : ℕ} (hp : p < 4) (hy : allowed m e y)
    (h : prefers m (team e s) y (fan b (.batch p (anchor s b)))) :
    ∃ i, i ≤ m ∧ y = z b i ∧ s.progress b < i ∧ p ≠ s.progress b % 4 := by
  let d := anchor s b
  have hd : d ≤ s.progress b := anchor_le s b
  obtain ⟨i,h1,h2,hi⟩ := auxiliary_only (g:=.batch p d) ⟨hp,hd.trans (s.bound b)⟩ hy
    (by simp only [fare,home,Group.height,mul_le_iff,d,max_self,helper,phase]; omega)
    (is_anchor s e b) h
  rw [fare,fare,mul_lt_iff] at hi
  have ha := h _ (is_current s e b)
  rw [h2] at ha
  simp only [on_fan,fare,mul_lt_iff] at ha
  have hdi : d < i := by
    by_contra! hn
    change helper p d i < helper p d d at hi
    simp [helper,max_eq_right hn] at hi
  have lt : s.progress b < i := by
    have hda : s.progress b ≤ d + 1 := by unfold d anchor; split <;> omega
    by_contra! hn
    have : i = s.progress b := by omega
    subst i
    exact (lt_irrefl _ ha)
  refine ⟨i,h1,h2,lt,?_⟩
  intro eq
  rw [eq] at ha
  exact (first_helper_later hd lt).not_gt ha

theorem far_later (hy : allowed m e y)
    (h : prefers m (team e s) y (fan b .far)) :
    ∃ i, i ≤ m ∧ y = z b i ∧ s.progress b < i := by
  obtain ⟨i,a,c,d⟩ := auxiliary_only (g:=.far) trivial hy
    (by simp only [fare,home,Group.height,Nat.mul_add]; unfold unitD; omega) (is_current s e b) h
  rw [fare,fare] at d
  exact ⟨i,a,c,by omega⟩

theorem waiting_last (hy : allowed m e y)
    (h : prefers m (team e s) y (fan b (.last (s.progress b)))) : False := by
  obtain ⟨i,_,_,hi⟩ := auxiliary_only (g:=.last (s.progress b)) (s.bound b) hy
    (by simp [fare,home,Group.height,mul_le_iff,special]) (is_current s e b) h
  rw [fare,fare,mul_lt_iff] at hi
  unfold special rad at hi
  split_ifs at hi <;> omega

theorem new_last (r : s.ready b) (lt : s.progress b < m)
    (hy : allowed m e y) :
    prefers m (team e s) y (fan b (.last (s.progress b+1))) ↔ y = z b (s.progress b+1) := by
  constructor
  · intro h
    obtain ⟨i,_,rfl,d⟩ := auxiliary_only (g:=.last (s.progress b+1)) lt hy
      (by simp [fare,home,Group.height,mul_le_iff,special]) (is_current s e b) h
    rw [fare,fare,mul_lt_iff] at d
    have eq := (special_prefers_iff (i:=i) (j:=s.progress b+1) (by omega)).mp d
    rw [eq]
  · rintro rfl
    apply (prefer_iff (x:=.fan (.last (s.progress b+1))) lt lt).2
    rw [anchor_ready r]
    simp only [localD,reduceCtorEq,ite_false,edge,fare,mul_lt_iff]
    exact ⟨(special_prefers_iff (j:=s.progress b+1) (by omega)).2 rfl,
      (special_prefers_iff (j:=s.progress b+1) (by omega)).2 rfl⟩
end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.localD
#print axioms ThreeCenters.Fresh.on_side
#print axioms ThreeCenters.Fresh.on_fan
#print axioms ThreeCenters.Fresh.at_goal
#print axioms ThreeCenters.Fresh.local_lt
#print axioms ThreeCenters.Fresh.at_seed
#print axioms ThreeCenters.Fresh.outside
#print axioms ThreeCenters.Fresh.stays_local
#print axioms ThreeCenters.Fresh.pin_only
#print axioms ThreeCenters.Fresh.auxiliary_only
#print axioms ThreeCenters.Fresh.prefer_iff
#print axioms ThreeCenters.Fresh.fixed_zero
#print axioms ThreeCenters.Fresh.fixed_site
#print axioms ThreeCenters.Fresh.batch_later
#print axioms ThreeCenters.Fresh.far_later
#print axioms ThreeCenters.Fresh.waiting_last
#print axioms ThreeCenters.Fresh.new_last
