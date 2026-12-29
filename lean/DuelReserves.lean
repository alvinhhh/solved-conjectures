import DegreeCaps

/-! Randomized integral matching with at most two choices per row and at
most k appearances of any offline vertex. The free probabilities on the
complete binary tree determine the reserve on one distinguished orbit. -/
namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def level : ℕ → ℝ
  | 0 => 1
  | n+1 => level n ^ 2 / 2

def penalty : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, q => q^2/4 + penalty n (q^2/2)/2

def target (k : ℕ) : ℝ := 1 - penalty (k-1) 1

def UnitQ (q : ℝ) : Prop := 0 ≤ q ∧ q ≤ 1

variable {k s t n : ℕ} {q r : ℝ}

theorem UnitQ.sq_le (h : UnitQ q) : q^2 ≤ q := by
  rw [sq]
  exact mul_le_of_le_one_right h.1 h.2

theorem UnitQ.mul (h : UnitQ q) (g : UnitQ r) : UnitQ (q*r) :=
  ⟨mul_nonneg h.1 g.1,(mul_le_of_le_one_right h.1 g.2).trans h.2⟩

theorem UnitQ.half (h : UnitQ q) : UnitQ (q/2) :=
  ⟨div_nonneg h.1 (by norm_num),(half_le_self h.1).trans h.2⟩

theorem UnitQ.evolve (h : UnitQ q) : UnitQ (q^2/2) :=
  ⟨div_nonneg (sq_nonneg _) (by norm_num),((half_le_self (sq_nonneg _)).trans h.sq_le).trans h.2⟩

theorem level_range (s : ℕ) : UnitQ (level s) := by
  induction s with
  | zero => exact ⟨by norm_num [level],by norm_num [level]⟩
  | succ s ih => rw [level]; exact ih.evolve

theorem level_drop (s : ℕ) : level (s+1) ≤ level s/2 := by
  rw [level]
  exact div_le_div_of_nonneg_right (level_range s).sq_le (by norm_num)

theorem level_separated (h : s < t) : level t ≤ level s/2 := by
  induction t, h using Nat.le_induction with
  | base => exact level_drop s
  | succ t _ ih => exact (level_drop t).trans ((half_le_self (level_range t).1).trans ih)

theorem penalty_range (n : ℕ) (h : UnitQ q) :
    0 ≤ penalty n q ∧ penalty n q ≤ q^2/3 := by
  induction n generalizing q with
  | zero => rw [penalty]; exact ⟨le_rfl,by positivity⟩
  | succ n ih =>
    obtain ⟨hp,hu⟩ := ih h.evolve
    rw [penalty]
    exact ⟨by positivity, by linarith only [hu,h.evolve.sq_le]⟩

theorem penalty_low (hn : 0 < n) (h : UnitQ q) : q^2/4 ≤ penalty n q := by
  obtain _ | n := n
  · omega
  rw [penalty]
  exact le_add_of_nonneg_right (div_nonneg (penalty_range n h.evolve).1 (by norm_num))

def Good (s : ℕ) (q : ℝ) : Prop := UnitQ q ∧ (s = 0 → q = 1) ∧ (0 < s → q ≤ 1/2)

theorem good_start : Good 0 1 := ⟨⟨by norm_num,le_rfl⟩,fun _ => rfl,fun h => (lt_irrefl 0 h).elim⟩

theorem good_zero (s : ℕ) : Good (s+1) 0 :=
  ⟨⟨le_rfl,zero_le_one⟩,fun h => by omega,fun _ => by norm_num⟩

theorem good_post (h : UnitQ q) (g : UnitQ r) (s : ℕ) :
    Good (s+1) (q*r/2) ∧ q*r/2 ≤ q/2 := by
  have hu := h.mul g
  refine ⟨⟨hu.half,fun h => by omega,fun _ => div_le_div_of_nonneg_right hu.2 (by norm_num)⟩,
    div_le_div_of_nonneg_right (mul_le_of_le_one_right h.1 g.2) (by norm_num)⟩

theorem Good.off (h : Good s q) (he : q ≠ level s) : q ≤ 1/2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact (he (h.2.1 rfl)).elim
  exact h.2.2 hs

theorem level_le (h : s ≤ t) : level t ≤ level s := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact (level_separated hlt).trans (half_le_self (level_range s).1)

theorem level_last (hs : 2 ≤ s) (ht : t < s) :
    level s ≤ 1/8 ∧ 4*level s ≤ level t := by
  have ha : level s ≤ 1/8 := (level_le hs).trans (by norm_num [level])
  refine ⟨ha,?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · rw [level]; linarith only [ha]
  have hb : level t ≤ 1/2 := (level_le (show 1 ≤ t from hp)).trans (by norm_num [level])
  have hc : level (t+1) ≤ level t / 4 := by
    rw [level]
    linarith only [mul_le_mul_of_nonneg_left hb (level_range t).1]
  linarith only [level_le (show t+1 ≤ s from ht),hc]

open scoped Classical in
/-- Different ages need different reserves even at identical virtual loads.
Only the proof needs the age or cap. The algorithm always tosses a fair coin. -/
def loss (k s : ℕ) (q : ℝ) : ℝ :=
  if q = level s then penalty (k-(s+1)) q else if 3 ≤ k then q/4 else 0

def reserve (k s : ℕ) (q : ℝ) : ℝ := q-loss k s q

theorem loss_orbit (k s : ℕ) :
    loss k s (level s) = penalty (k-(s+1)) (level s) := by simp [loss]

theorem loss_off (hk : 3 ≤ k) (he : q ≠ level s) : loss k s q = q/4 := by
  simp [loss,he,hk]

theorem reserve_start (k : ℕ) : reserve k 0 1 = target k := by
  unfold reserve target
  exact congrArg (fun x : ℝ => 1-x) (loss_orbit k 0)

theorem loss_range (k s : ℕ) (h : UnitQ q) :
    0 ≤ loss k s q ∧ loss k s q ≤ q/2 := by
  unfold loss
  split
  · obtain ⟨hl,hu⟩ := penalty_range (k-(s+1)) h
    exact ⟨hl,by linarith only [hu,h.sq_le,h.1]⟩
  · split <;> constructor <;> linarith only [h.1]

theorem loss_after (k s : ℕ) (h : UnitQ q) (hs : q ≤ 1/2) :
    loss k s q ≤ q/4 := by
  unfold loss
  split
  · have hm := mul_le_mul_of_nonneg_left hs h.1
    linarith only [hm,h.1,(penalty_range (k-(s+1)) h).2]
  · split <;> linarith only [h.1]

theorem loss_min (hk : 3 ≤ k) (hs : s+1 < k) (h : UnitQ q) : q^2/4 ≤ loss k s q := by
  unfold loss
  split
  · exact penalty_low (by omega) h
  · exact div_le_div_of_nonneg_right h.sq_le (by norm_num)

theorem reserve_range (k s : ℕ) (h : UnitQ q) :
    q/2 ≤ reserve k s q ∧ reserve k s q ≤ q := by
  unfold reserve
  obtain ⟨hl,hu⟩ := loss_range k s h
  constructor <;> linarith only [hl,hu]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
noncomputable section

variable {k s t : ℕ} {q r z : ℝ}

private theorem mixed (q : ℝ) (g : UnitQ r) (hr : r ≤ 1/2) :
    5*(q*r/2)/4 ≤ q^2/4+r/4 := by
  have hp : 0 ≤ r*(16-25*r) :=
    mul_nonneg g.1 (by linarith only [hr])
  linarith only [hp,sq_nonneg (4*q-5*r)]

private theorem separate (g : UnitQ r) (he : r ≤ q/2) :
    5*(q*r/2)/4 ≤ q^2/4+r^2/4 := by
  have hp := mul_nonneg (show 0 ≤ q-2*r by linarith only [he])
    (show 0 ≤ 2*q-r by linarith only [he,g.1])
  linarith only [hp]

private theorem tight (hs : s+1 < k) :
    level s*level s/2 + loss k (s+1) (level s*level s/2) ≤
      loss k s (level s) + loss k s (level s) := by
  rw [← sq,← show level (s+1) = level s^2/2 from rfl,
    loss_orbit,loss_orbit,show k-(s+1)=k-(s+1+1)+1 by omega,penalty,
    show level (s+1) = level s^2/2 from rfl]
  exact le_of_eq (by ring)

private theorem below_cap (hk : 3 ≤ k) (hs : s+1 < k) (ht : t+1 < k)
    (h : Good s q) (g : Good t r) :
    q*r/2 + loss k (t+1) (q*r/2) ≤ loss k s q + loss k t r := by
  have hz := (good_post h.1 g.1 t).1
  have hu := loss_after k (t+1) hz.1 (hz.2.2 (by omega))
  have hl := loss_min hk hs h.1
  have hr := loss_min hk ht g.1
  by_cases er : r = level t
  · by_cases eq : q = level s
    · subst q r
      rcases lt_trichotomy s t with hst | hst | hst
      · linarith only [hu,hl,hr,separate g.1 (level_separated hst)]
      · subst t; exact tight hs
      · linarith only [hu,hl,hr,separate h.1 (level_separated hst)]
    · linarith only [hu,hr,loss_off hk eq,mixed r h.1 (h.off eq)]
  · linarith only [hu,hl,loss_off hk er,mixed q g.1 (g.off er)]

private theorem last_paid (hk : 3 ≤ k) (hs : k = s+1) (ht : t+1 < k)
    (h : Good s q) (g : Good t r) :
    q*r/2 + loss k (t+1) (q*r/2) ≤ loss k s q + loss k t r := by
  have hz := (good_post h.1 g.1 t).1
  have hu := loss_after k (t+1) hz.1 (hz.2.2 (by omega))
  have hl := (loss_range k s h.1).1
  have hr := loss_min hk ht g.1
  by_cases eq : q = level s
  · subst q
    obtain ⟨hs',hd⟩ := level_last (s:=s) (t:=t) (by omega) (by omega)
    by_cases er : r = level t
    · subst r
      linarith only [hl,hr,hu,mul_le_mul_of_nonneg_right hd g.1.1,sq_nonneg (level t)]
    · linarith only [hl,loss_off hk er,hu,mul_le_mul_of_nonneg_right hs' g.1.1,g.1.1]
  · linarith only [hu,hr,loss_off hk eq,mixed r h.1 (h.off eq)]

private theorem two_paid (hs : s < 2) (h : Good s q) :
    q*1/2 + loss 2 1 (q*1/2) ≤ loss 2 s q + loss 2 0 1 := by
  have hz : loss 2 1 (q*1/2) = 0 := by
    unfold loss
    split <;> norm_num [penalty]
  have ho : loss 2 0 1 = 1/4 := by norm_num [loss,level,penalty]
  rw [hz,ho]
  rcases Nat.eq_zero_or_pos s with he | hp
  · rw [h.2.1 he,he,ho]; norm_num
  have he : s = 1 := by omega
  subst s
  linarith only [h.2.2 hp,(loss_range 2 1 h.1).1]

/-- The only debit not already covered by dropping one reserve is for a
second incident vertex that can still appear on a future row. -/
theorem fair_loss (hs : s < k) (ht : t+1 < k) (h : Good s q) (g : Good t r) :
    q*r/2 + loss k (t+1) (q*r/2) ≤ loss k s q + loss k t r := by
  by_cases hk : 3 ≤ k
  · rcases (show s+1 ≤ k from hs).eq_or_lt with he | he
    · exact last_paid hk he.symm ht h g
    exact below_cap hk he ht h g
  have hk' : k = 2 := by omega
  have ht' : t = 0 := by omega
  have hr : r = 1 := g.2.1 ht'
  subst k t r
  exact two_paid hs h

/-- Keep the previous reserve after the last permitted appearance. -/
def keep (k s : ℕ) (q z : ℝ) :=
  if s+1 < k then reserve k (s+1) z else reserve k s q

theorem keep_bounds (h : Good s q) (hz : UnitQ z) (hle : z ≤ q/2) (k : ℕ) :
    0 ≤ keep k s q z ∧ keep k s q z ≤ reserve k s q := by
  have hp := (reserve_range k s h.1).1
  rw [keep]
  split
  · obtain ⟨ha,hb⟩ := reserve_range k (s+1) hz
    exact ⟨by linarith only [ha,hz.1],hb.trans (hle.trans hp)⟩
  · exact ⟨by linarith only [hp,h.1.1],le_rfl⟩

theorem pair_pay (hs : s < k) (h : Good s q) (g : Good t r) :
    reserve k s q + (reserve k t r - keep k t r (q*r/2)) ≤ q+r-(q*r/2+q*r/2) := by
  rw [keep]
  split
  · rename_i ht
    unfold reserve
    linarith only [fair_loss hs ht h g]
  · linarith only [(reserve_range k s h.1).2,mul_le_of_le_one_left g.1.1 h.1.2]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def bound : Load
  | [], _ => 1
  | U :: h, i => if i ∈ U then
      ∑ j ∈ U.erase i, bound h i * bound h j / 2
    else bound h i

def token (k : ℕ) : Load
  | [], _ => target k
  | U :: h, i => if i ∈ U ∧ visits h i + 1 < k then
      reserve k (visits h i+1) (bound (U :: h) i)
    else token k h i

def virtualLoad : Load := fun h i => 1 - bound h i
def paid (k : ℕ) : Load := fun h i => target k - token k h i

variable {i j k : ℕ} {V U : Block} {h : History}

theorem bound_out (h : History) (hi : i ∉ U) : bound (U::h) i = bound h i := by
  rw [bound,ite_eq_right hi]

theorem token_out (k : ℕ) (h : History) (hi : i ∉ U) : token k (U::h) i = token k h i := by
  rw [token,ite_eq_right (fun p => hi p.1)]

theorem bound_solo (h : History) (i : ℕ) : bound ({i}::h) i = 0 := by
  simp [bound]

theorem bound_left (h : History) (ne : i ≠ j) :
    bound ({i,j}::h) i = bound h i * bound h j / 2 := by
  have he : ({i,j} : Block).erase i = {j} := by
    ext a
    simp only [mem_erase,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨hn,hh⟩ => hh.resolve_left hn
    · rintro rfl; exact ⟨ne.symm,Or.inr rfl⟩
  rw [bound,ite_eq_left (mem_insert_self ..),he,sum_singleton]

theorem bound_right (h : History) (ne : i ≠ j) :
    bound ({i,j}::h) j = bound h j * bound h i / 2 := by
  rw [pair_comm,bound_left h ne.symm]

theorem legal_card (hl : Legal 2 V (U::h)) : U.card ≤ 2 :=
  (hl U (List.mem_cons_self ..)).2

theorem cases_row (hc : U.card ≤ 2) :
    U = ∅ ∨ (∃ i, U = {i}) ∨ ∃ i j, i ≠ j ∧ U = {i,j} := by
  by_cases he : U.card = 0
  · exact Or.inl (card_eq_zero.mp he)
  by_cases hf : U.card = 1
  · exact Or.inr (Or.inl (card_eq_one.mp hf))
  exact Or.inr (Or.inr (card_eq_two.mp (by omega)))

theorem good_bound (hl : Legal 2 V h) (i : ℕ) :
    Good (visits h i) (bound h i) := by
  induction h generalizing i with
  | nil => exact good_start
  | cons U h ih =>
    have hp : Legal 2 V h := fun A hA => hl A (List.mem_cons_of_mem U hA)
    by_cases hi : i ∈ U
    · rw [visits,ite_eq_left hi]
      rcases cases_row (legal_card hl) with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
      · simp at hi
      · obtain rfl := mem_singleton.mp hi
        rw [bound_solo]; exact good_zero _
      · simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [bound_left h ne]
          exact (good_post (ih hp _).1 (ih hp _).1 _).1
        · rw [bound_right h ne]
          exact (good_post (ih hp _).1 (ih hp _).1 _).1
    · rw [visits,ite_eq_right hi,bound_out h hi]; exact ih hp i

theorem token_before (hi : visits h i < k) :
    token k h i = reserve k (visits h i) (bound h i) := by
  induction h with
  | nil => exact (reserve_start k).symm
  | cons U h ih =>
    rw [visits] at hi ⊢
    by_cases hu : i ∈ U
    · rw [ite_eq_left hu] at hi ⊢
      rw [token,ite_eq_left ⟨hu,hi⟩]
    · rw [ite_eq_right hu] at hi ⊢
      rw [token_out k h hu,bound_out h hu,ih hi]

theorem before_row (hl : Both k 2 V (U::h)) (hi : i ∈ U) : visits h i < k := by
  have hh := hl.2 i
  rw [visits,ite_eq_left hi] at hh
  exact hh

theorem token_after (hl : Both k 2 V (U::h)) (hi : i ∈ U) :
    token k (U::h) i = keep k (visits h i) (bound h i) (bound (U::h) i) := by
  simp only [token,hi,true_and,keep,token_before (before_row hl hi)]

theorem step_decrease (hl : Both k 2 V (U::h)) (hi : i ∈ U) :
    bound (U::h) i ≤ bound h i/2 := by
  rcases cases_row (legal_card hl.1) with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
  · simp at hi
  · obtain rfl := mem_singleton.mp hi
    rw [bound_solo]; exact div_nonneg (good_bound hl.prev.1 _).1.1 (by norm_num)
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [bound_left h ne]
      exact (good_post (good_bound hl.prev.1 _).1 (good_bound hl.prev.1 _).1 0).2
    · rw [bound_right h ne]
      exact (good_post (good_bound hl.prev.1 _).1 (good_bound hl.prev.1 _).1 0).2

theorem token_bounds (hl : Both k 2 V (U::h)) (hi : i ∈ U) :
    0 ≤ token k (U::h) i ∧ token k (U::h) i ≤ token k h i := by
  rw [token_after hl hi,token_before (before_row hl hi)]
  exact keep_bounds (good_bound hl.prev.1 i) (good_bound hl.1 i).1 (step_decrease hl hi) k

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {i j k : ℕ} {V U W : Block} {h : History}

theorem paid_change (k : ℕ) (h : History) (hu : U ⊆ V) :
    mass (paid k) (U::h) V - mass (paid k) h V =
    mass (token k) h U - mass (token k) (U::h) U := by
  rw [mass_stay (x:=paid k) (h:=h) (H:=U::h) (S:=U)
    (fun i hi => by rw [paid,paid,token_out k h hi]) hu]
  simp only [mass,paid,sum_sub_distrib]
  ring

theorem virtual_change (h : History) (hu : U ⊆ V) :
    mass virtualLoad (U::h) V - mass virtualLoad h V =
    mass bound h U - mass bound (U::h) U := by
  rw [mass_stay (x:=virtualLoad) (h:=h) (H:=U::h) (S:=U)
    (fun i hi => by rw [virtualLoad,virtualLoad,bound_out h hi]) hu]
  simp only [mass,virtualLoad,sum_sub_distrib]
  ring

theorem paid_duo (hl : Both k 2 V ({i,j}::h)) (ne : i ≠ j) :
    token k h i + (token k h j - token k ({i,j}::h) j) ≤
      bound h i + bound h j - (bound ({i,j}::h) i + bound ({i,j}::h) j) := by
  have hi : i ∈ ({i,j} : Block) := mem_insert_self ..
  have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
  rw [token_after hl hj,token_before (before_row hl hi),token_before (before_row hl hj),
    bound_left h ne,bound_right h ne,mul_comm (bound h j) (bound h i)]
  exact pair_pay (before_row hl hi) (good_bound hl.prev.1 i) (good_bound hl.prev.1 j)

theorem paid_edge (hl : Both k 2 V (U::h)) (hi : i ∈ U) :
    token k (U::h) i + (mass (paid k) (U::h) V - mass (paid k) h V) ≤
    mass virtualLoad (U::h) V - mass virtualLoad h V := by
  rw [paid_change k h hl.now,virtual_change h hl.now]
  rcases cases_row (legal_card hl.1) with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
  · simp at hi
  · obtain rfl := mem_singleton.mp hi
    simp only [mass,sum_singleton,bound_solo,sub_zero,add_sub_cancel]
    rw [token_before (before_row hl hi)]
    exact (reserve_range k _ (good_bound hl.prev.1 _).1).2
  · have h₁ := paid_duo hl ne
    have h₂ := paid_duo (V:=V) (k:=k) (h:=h) (by rwa [pair_comm b a]) ne.symm
    rw [pair_comm b a] at h₂
    simp only [mass,sum_pair ne]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> linarith only [h₁,h₂]

theorem virtual_ledger (k : ℕ) (V : Block) :
    Ledger k 2 V virtualLoad (paid k) (target k) where
  init := by intro i; simp [paid,token]
  value := by intro i; simp [virtualLoad,bound]
  rise := by
    intro h U hl i
    by_cases hi : i ∈ U
    · exact sub_le_sub_left (token_bounds hl hi).2 _
    · rw [paid,paid,token_out k h hi]
  funded := by
    intro h U hl
    rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · rw [paid_change k h hl.now,virtual_change h hl.now]
      simp [mass]
    · exact (le_add_of_nonneg_left (token_bounds hl hi).1).trans (paid_edge hl hi)
  edge := by
    intro h U hl i hi
    rw [paid]
    linarith only [paid_edge hl hi]

theorem potential_bound (hl : Both k 2 V h) (hm : Matching h W) :
    target k * W.card ≤ mass virtualLoad h V :=
  (virtual_ledger k V).guarantee h.length h W rfl hl hm

end
end DegreeGap.Duel
