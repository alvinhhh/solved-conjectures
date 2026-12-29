import DuelPolicy

namespace DegreeGap.Duel
noncomputable section

variable {q r : ℝ} {s t k : ℕ}

theorem level_power (s : ℕ) : level s = (1/2 : ℝ)^(2^s-1 : ℕ) := by
  induction s with
  | zero => simp [level]
  | succ s ih =>
    have hp : 0 < (2:ℕ)^s := by positivity
    have he : 2^(s+1)-1 = (2^s-1)*2+1 := by rw [pow_succ]; omega
    rw [level,ih,he,pow_succ (1/2:ℝ) ((2^s-1)*2),pow_mul]
    ring

private theorem small_pair (h : Good s q) (g : Good t r)
    (hz : level 2 < q*r/2) :
    q*r/2 + loss 2 (t+1) (q*r/2) ≤ loss 2 s q + loss 2 t r := by
  have hzero : loss 2 (t+1) (q*r/2) = 0 := by
    rw [loss,show 2-(t+1+1)=0 by omega]
    split <;> norm_num [penalty]
  have ho : loss 2 0 1 = 1/4 := by norm_num [loss,level,penalty]
  rw [hzero]
  rcases Nat.eq_zero_or_pos s with rfl | hp
  · rw [h.2.1 rfl,ho]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [g.2.1 rfl,ho]; norm_num
    · linarith only [g.2.2 ht,(loss_range 2 t g.1).1]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [g.2.1 rfl,ho]; linarith only [h.2.2 hp,(loss_range 2 s h.1).1]
  have hc := mul_le_mul (h.2.2 hp) (g.2.2 ht) g.1.1 (by norm_num)
  norm_num [level] at hz
  linarith only [hz,hc]

private theorem product_floor (hk : 1 ≤ k) (g : Good t r)
    (hz : level k < q*r/2) (he : q = level s) (hs : k ≤ s+1) :
    level (k-1) < r := by
  by_contra! hn
  have hh : q ≤ level (k-1) := he.le.trans (level_le (by omega))
  have hu := mul_le_mul hh hn g.1.1 (level_range _).1
  have ha : level k = level (k-1)^2/2 := by
    simpa only [Nat.sub_add_cancel hk] using
      (show level (k-1+1) = level (k-1)^2/2 from rfl)
  rw [ha,sq] at hz
  linarith only [hu,hz]

private theorem outer_price (hk : 3 ≤ k) (h : Good s q) (g : Good t r)
    (hz : level k < q*r/2) (he : q = level s) (hs : k ≤ s+1) :
    5*(q*r/2)/4 ≤ loss k s q + loss k t r := by
  have hr := product_floor (by omega : 1 ≤ k) g hz he hs
  have hh := (loss_range k s h.1).1
  subst q
  have hu : level s ≤ 1/8 := (level_le (show 2 ≤ s by omega)).trans (by norm_num [level])
  by_cases he : r = level t
  · subst r
    have ht : t < k-1 := lt_of_not_ge (fun hn => hr.not_ge (level_le hn))
    have hx := (level_last (s:=s) (t:=t) (by omega) (by omega)).2
    linarith only [mul_le_mul_of_nonneg_right hx g.1.1,hh,
      loss_min hk (show t+1 < k by omega) g.1,sq_nonneg (level t)]
  · linarith only [mul_le_mul_of_nonneg_right hu g.1.1,loss_off hk he,hh,g.1.1]

private theorem mixed_price (hk : 3 ≤ k) (g : Good t r)
    (he : r ≠ level t) (hl : q^2/4 ≤ loss k s q) :
    5*(q*r/2)/4 ≤ loss k s q + loss k t r := by
  have hp : 0 ≤ r*(16-25*r) := mul_nonneg g.1.1 (by linarith only [g.off he])
  linarith only [hp,sq_nonneg (4*q-5*r),loss_off hk he,hl]

private theorem main_price (hk : 3 ≤ k) (h : Good s q) (g : Good t r)
    (hz : level k < q*r/2) :
    q*r/2 + loss k (t+1) (q*r/2) ≤ loss k s q + loss k t r := by
  have hb := (good_post h.1 g.1 t).1
  have hu := loss_after k (t+1) hb.1 (hb.2.2 (by omega))
  have hz' : level k < r*q/2 := by rwa [mul_comm r]
  by_cases ho : q = level s ∧ k ≤ s+1
  · linarith only [hu,outer_price hk h g hz ho.1 ho.2]
  by_cases hx : r = level t ∧ k ≤ t+1
  · linarith only [hu,outer_price hk g h hz' hx.1 hx.2]
  have hl : q^2/4 ≤ loss k s q := by
    by_cases he : q = level s
    · exact loss_min hk (lt_of_not_ge (fun hn => ho ⟨he,hn⟩)) h.1
    · rw [loss_off hk he]; exact div_le_div_of_nonneg_right h.1.sq_le (by norm_num)
  by_cases er : r = level t
  · have ht : t+1 < k := lt_of_not_ge (fun hn => hx ⟨er,hn⟩)
    by_cases eq : q = level s
    · have hs : s+1 < k := lt_of_not_ge (fun hn => ho ⟨eq,hn⟩)
      exact fair_loss (by omega) ht h g
    · linarith only [hu,mixed_price hk h eq (loss_min hk ht g.1)]
  · linarith only [hu,mixed_price hk g er hl]

/-- A future hit under the size promise forces the current positive
free marginal to be strictly above the next tournament level. -/
theorem large_paid (hk : 1 ≤ k) (h : Good s q) (g : Good t r)
    (hz : level k < q*r/2) :
    reserve k s q + (reserve k t r - reserve k (t+1) (q*r/2)) ≤
      q+r-(q*r/2+q*r/2) := by
  unfold reserve
  by_cases h3 : 3 ≤ k
  · linarith only [main_price h3 h g hz]
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · norm_num [level] at hz
    linarith only [hz,(h.1.mul g.1).2]
  · linarith only [small_pair h g hz]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def Ranked (k : ℕ) (h : History) : Prop :=
  ∀ W, Matching h W → W.card < 2^k

def Retain (k : ℕ) (h : History) (i : ℕ) : Prop :=
  ∀ W, Matching h W → i ∉ W → W.card+1 < 2^k

def free (V : Block) : Load := fun h i => vac (half V) h {i}

variable {V U : Block} {h : History} {i j k : ℕ}

theorem Ranked.prev (hr : Ranked k (U::h)) : Ranked k h :=
  fun W hw => hr W (.skip U hw)

theorem Retain.prev (hr : Retain k (U::h) i) : Retain k h i :=
  fun W hw => hr W (.skip U hw)

theorem Ranked.before (hr : Ranked k (U::h)) (hi : i ∈ U) : Retain k h i := by
  intro W hw hn
  have he := hr _ (.edge hw hi hn)
  rwa [card_insert_of_notMem hn] at he

theorem free_range (V : Block) (h : History) (i : ℕ) : UnitQ (free V h i) := by
  rw [free,vac_load]
  exact ⟨sub_nonneg.mpr ((half V).feasible.hi h i),
    sub_le_self _ ((half V).feasible.lo h i)⟩

theorem free_miss (V : Block) (h : History) (hi : i ∉ U) :
    free V (U::h) i = free V h i :=
  vac_miss _ h (by simpa using hi)

theorem good_free (hl : Legal 2 V h) (i : ℕ) : Good (visits h i) (free V h i) := by
  refine ⟨free_range ..,?_,fun hs => (vacancy_bound hl i).trans ((good_bound hl i).2.2 hs)⟩
  clear hl
  induction h with
  | nil => intro _; exact vac_start _ _
  | cons U h ih =>
    by_cases hu : i ∈ U
    · simp [visits,hu]
    · rw [visits,ite_eq_right hu,free_miss V h hu]; exact ih

theorem free_joint (h : History) (hu : ({i,j} : Block) ⊆ V) (ne : i ≠ j) :
    free V ({i,j}::h) i = vac (half V) h {i,j}/2 := by
  rw [free,vac_pair h hu ne (mem_singleton_self i),ite_eq_right (by simpa using ne.symm)]
  rw [pair_comm]

theorem free_joint_right (h : History) (hu : ({i,j} : Block) ⊆ V) (ne : i ≠ j) :
    free V ({i,j}::h) j = vac (half V) h {i,j}/2 := by
  rw [pair_comm] at hu ⊢
  exact free_joint h hu ne.symm

theorem free_decay (hl : Legal 2 V (U::h)) (hi : i ∈ U) :
    free V (U::h) i ≤ free V h i/2 := by
  obtain ⟨hs,hc⟩ := hl U (List.mem_cons_self ..)
  rcases cases_row hc with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
  · simp at hi
  · obtain rfl := mem_singleton.mp hi
    rw [free,vac_solo _ (singleton_subset_iff.mp hs) (mem_singleton_self _)]
    exact div_nonneg (free_range ..).1 (by norm_num)
  · have hh : free V ({a,b}::h) i = vac (half V) h {a,b}/2 := by
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact free_joint h hs ne
      · exact free_joint_right h hs ne
    rw [hh]
    exact div_le_div_of_nonneg_right (vac_le _ _ (singleton_subset_iff.mpr hi)) (by norm_num)

theorem joint_shape (hl : Legal 2 V h) (ne : i ≠ j) (hr : Retain k ({i,j}::h) j) :
    vac (half V) h {i,j} = 0 ∨
      vac (half V) h {i,j} = free V h i * free V h j ∧
      level k < free V h i * free V h j/2 := by
  rcases certify hl {i,j} with hz | ⟨he,W,hm,hd,hp⟩
  · exact Or.inl hz
  have hx : 0 < vac (half V) h {i,j} := by rw [hp]; positivity
  have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
  have hi : i ∈ ({i,j} : Block) := mem_insert_self ..
  have eq : vac (half V) h {i,j} = free V h i * free V h j := by
    rw [free,free,vacancy_eq hl hi hx,vacancy_eq hl hj hx,he,prod_pair ne]
  refine Or.inr ⟨eq,?_⟩
  have hni := disjoint_right.mp hd hi
  have hnj := disjoint_right.mp hd hj
  have hw := hr _ (.edge hm hi hni) (by simp [ne.symm,hnj])
  rw [card_insert_of_notMem hni] at hw
  rw [← eq,hp,level_power,show (1/2:ℝ)^W.card/2 = (1/2:ℝ)^(W.card+1) by
    rw [pow_succ]; ring]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

open scoped Classical in
def hold (k : ℕ) (V : Block) : Load
  | [], _ => target k
  | U::h, i =>
    if i ∈ U ∧ Retain k (U::h) i then
      reserve k (visits h i+1) (free V (U::h) i)
    else hold k V h i

def credit (k : ℕ) (V : Block) : Load := fun h i => target k - hold k V h i

variable {k i j : ℕ} {V U : Block} {h : History}

theorem hold_miss (k : ℕ) (V : Block) (h : History) (hi : i ∉ U) :
    hold k V (U::h) i = hold k V h i := by
  rw [hold,ite_eq_right (fun hu => hi hu.1)]

theorem hold_before (V : Block) (hr : Retain k h i) :
    hold k V h i = reserve k (visits h i) (free V h i) := by
  induction h with
  | nil =>
    rw [hold,visits,free,vac_start,reserve_start]
  | cons U h ih =>
    by_cases hi : i ∈ U
    · rw [hold,ite_eq_left ⟨hi,hr⟩,visits,ite_eq_left hi]
    rw [hold_miss k V h hi,visits,ite_eq_right hi,free_miss V h hi,ih hr.prev]

theorem hold_bounds (hl : Legal 2 V (U::h)) (hr : Ranked k (U::h)) (hi : i ∈ U) :
    0 ≤ hold k V (U::h) i ∧ hold k V (U::h) i ≤ hold k V h i := by
  have hq := free_range V h i
  obtain ⟨ha,_⟩ := reserve_range k (visits h i) hq
  rw [hold,hold_before V (hr.before hi)]
  split
  · obtain ⟨hb,hc⟩ := reserve_range k (visits h i+1) (free_range V (U::h) i)
    exact ⟨by linarith only [hb,(free_range V (U::h) i).1],
      hc.trans ((free_decay hl hi).trans ha)⟩
  · exact ⟨by linarith only [ha,hq.1],le_rfl⟩

theorem credit_rise (hl : Legal 2 V (U::h)) (hr : Ranked k (U::h)) (i : ℕ) :
    credit k V h i ≤ credit k V (U::h) i := by
  by_cases hi : i ∈ U
  · exact sub_le_sub_left (hold_bounds hl hr hi).2 _
  · rw [credit,credit,hold_miss k V h hi]

theorem hold_two (hk : 1 ≤ k) (hl : Legal 2 V ({i,j}::h)) (hr : Ranked k ({i,j}::h))
    (ne : i ≠ j) :
    hold k V h i + (hold k V h j - hold k V ({i,j}::h) j) ≤
      free V h i + free V h j - (free V ({i,j}::h) i + free V ({i,j}::h) j) := by
  have hi : i ∈ ({i,j} : Block) := mem_insert_self ..
  have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
  have hg : Legal 2 V h := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  have hs := (hl _ (List.mem_cons_self ..)).1
  have ha := (reserve_range k (visits h i) (free_range V h i)).2
  rw [hold,hold_before V (hr.before hi),hold_before V (hr.before hj)]
  split
  · rename_i he
    rw [free_joint h hs ne,free_joint_right h hs ne]
    rcases joint_shape hg ne he.2 with hz|⟨heq,hb⟩
    · have hn := (reserve_range k (visits h j+1) (q:=0) ⟨le_rfl,zero_le_one⟩).1
      rw [hz,zero_div]
      linarith only [hn,ha,(reserve_range k (visits h j) (free_range V h j)).2]
    · rw [heq]
      exact large_paid hk (good_free hg i) (good_free hg j) hb
  · rw [free_joint h hs ne,free_joint_right h hs ne]
    have he : vac (half V) h {i,j} ≤ free V h j :=
      vac_le _ _ (singleton_subset_iff.mpr hj)
    linarith only [he,ha]

theorem credit_change (k : ℕ) (h : History) (hu : U ⊆ V) :
    mass (credit k V) (U::h) V - mass (credit k V) h V =
    mass (hold k V) h U - mass (hold k V) (U::h) U := by
  rw [mass_stay (x:=credit k V) (h:=h) (H:=U::h) (S:=U)
    (fun i hi => by rw [credit,credit,hold_miss k V h hi]) hu]
  simp only [mass,credit,sum_sub_distrib]
  ring

theorem free_change (h : History) (hu : U ⊆ V) :
    mass (half V).load (U::h) V - mass (half V).load h V =
    mass (free V) h U - mass (free V) (U::h) U := by
  rw [mass_stay (x:=(half V).load) (h:=h) (H:=U::h) (S:=U)
    ((half V).feasible.stay h U) hu]
  simp only [mass,free,vac_load,sum_sub_distrib]
  ring

theorem credit_edge (hk : 1 ≤ k) (hl : Legal 2 V (U::h)) (hr : Ranked k (U::h))
    (hi : i ∈ U) :
    hold k V (U::h) i + (mass (credit k V) (U::h) V - mass (credit k V) h V) ≤
    mass (half V).load (U::h) V - mass (half V).load h V := by
  obtain ⟨hs,hc⟩ := hl U (List.mem_cons_self ..)
  rw [credit_change k h hs,free_change h hs]
  rcases cases_row hc with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
  · simp at hi
  · obtain rfl := mem_singleton.mp hi
    have he : free V ({i}::h) i = 0 :=
      vac_solo _ (singleton_subset_iff.mp hs) (mem_singleton_self _)
    simp only [mass,sum_singleton,he,sub_zero,add_sub_cancel]
    rw [hold_before V (hr.before hi)]
    exact (reserve_range k _ (free_range ..)).2
  · have h₁ := hold_two hk hl hr ne
    have h₂ := hold_two (V:=V) (h:=h) hk (by rwa [pair_comm b a])
      (by rwa [pair_comm b a]) ne.symm
    rw [pair_comm b a] at h₂
    simp only [mass,sum_pair ne]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> linarith only [h₁,h₂]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {V U W : Block} {h : History} {k : ℕ}

theorem credit_funded (hk : 1 ≤ k) (hl : Legal 2 V (U::h)) (hr : Ranked k (U::h)) :
    mass (credit k V) (U::h) V - mass (credit k V) h V ≤
    mass (half V).load (U::h) V - mass (half V).load h V := by
  rcases U.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [credit_change k h (empty_subset V),free_change h (empty_subset V)]
    simp [mass]
  exact (le_add_of_nonneg_left (hold_bounds hl hr hi).1).trans (credit_edge hk hl hr hi)

theorem credit_bound (hk : 1 ≤ k) (hl : Legal 2 V h) (hr : Ranked k h)
    (hm : Matching h W) :
    target k * W.card + mass (credit k V) h V ≤
      mass (half V).load h V + mass (credit k V) h W ∧
    W ⊆ V ∧ ∀ i, 0 ≤ credit k V h i := by
  induction hm with
  | nil => simp [mass,credit,hold,(half V).feasible.start]
  | @skip h W U _ ih =>
    obtain ⟨hp,hw,hn⟩ := ih (fun A hA => hl A (List.mem_cons_of_mem U hA)) hr.prev
    have ha : mass (credit k V) h W ≤ mass (credit k V) (U::h) W :=
      sum_le_sum fun i _ => credit_rise hl hr i
    exact ⟨by linarith only [hp,ha,credit_funded hk hl hr],hw,
      fun i => (hn i).trans (credit_rise hl hr i)⟩
  | @edge h W U i _ hi hni ih =>
    obtain ⟨hp,hw,hn⟩ := ih (fun A hA => hl A (List.mem_cons_of_mem U hA)) hr.prev
    have ha : mass (credit k V) h W ≤ mass (credit k V) (U::h) W :=
      sum_le_sum fun j _ => credit_rise hl hr j
    have he : mass (credit k V) (U::h) (insert i W) =
        (target k - hold k V (U::h) i) + mass (credit k V) (U::h) W := sum_insert hni
    refine ⟨?_,insert_subset ((hl _ (List.mem_cons_self ..)).1 hi) hw,
      fun j => (hn j).trans (credit_rise hl hr j)⟩
    rw [card_insert_of_notMem hni,Nat.cast_add,Nat.cast_one,he]
    linarith only [hp,ha,credit_edge hk hl hr hi]

theorem by_rank (hk : 1 ≤ k) (hl : Legal 2 V h) (hr : Ranked k h) (hm : Matching h W) :
    target k * W.card ≤ mass (half V).load h V := by
  obtain ⟨hp,hw,hn⟩ := credit_bound hk hl hr hm
  have hi : mass (credit k V) h W ≤ mass (credit k V) h V :=
    sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => hn i)
  linarith only [hp,hi]

theorem Ranked.by_length (hlen : h.length < 2^k) : Ranked k h := by
  intro W hm
  refine lt_of_le_of_lt ?_ hlen
  clear hlen
  induction hm with
  | nil => simp
  | skip _ _ ih => rw [List.length_cons]; omega
  | edge _ _ hn ih => rw [List.length_cons,card_insert_of_notMem hn]; omega

theorem Ranked.by_labels (hl : Legal 2 V h) (hcard : V.card < 2^k) : Ranked k h := by
  intro W hm
  apply lt_of_le_of_lt _ hcard
  apply card_le_card
  induction hm with
  | nil => exact empty_subset _
  | @skip h W U _ ih => exact ih (fun A ha => hl A (List.mem_cons_of_mem U ha))
  | @edge h W U i _ hi _ ih =>
    exact insert_subset ((hl U (List.mem_cons_self ..)).1 hi)
      (ih (fun A ha => hl A (List.mem_cons_of_mem U ha)))

theorem uniform_guarantee (hk : 1 ≤ k) (hl : Legal 2 V h)
    (hp : Offline k h ∨ Ranked k h) (hm : Matching h W) :
    target k * W.card ≤ mass (half V).load h V := by
  rcases hp with ha|hb
  · exact attains ⟨hl,ha⟩ hm
  · exact by_rank hk hl hb hm

end
end DegreeGap.Duel
