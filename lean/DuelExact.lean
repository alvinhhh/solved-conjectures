import DuelValue

/-! Sharp loss when the matching size is specified exactly. Each merge
joins two trees of currently outstanding labels in a comparison matching. -/
namespace DegreeGap.Duel
open Finset
noncomputable section

def Peak (n : ℕ) (T : Tree) : Prop :=
  T.size = n ∧ ∀ U : Tree, U.size = n → U.cost ≤ T.cost

theorem peak_exists (n : ℕ) (hn : 0 < n) : ∃ T, Peak n T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨Tree.leaf,rfl,?_⟩
      intro T ht
      cases T with
      | leaf => exact le_rfl
      | fork u v =>
        rw [Tree.size] at ht
        have ha := u.size_pos
        have hb := v.size_pos
        omega
    let I := (range n).erase 0
    have mem (i : ℕ) : i ∈ I ↔ i ≠ 0 ∧ i < n := by simp [I]
    let best (i : ℕ) : Tree :=
      if hi : i ≠ 0 ∧ i < n then (ih i hi.2 (by omega)).choose else Tree.leaf
    have sub (i : ℕ) (hi : 0 < i) (hl : i < n) : Peak i (best i) := by
      dsimp only [best]
      rw [dite_eq_left (show i ≠ 0 ∧ i < n by omega)]
      exact (ih i hl hi).choose_spec
    let F := fun i => Tree.fork (best i) (best (n-i))
    have spec (i : ℕ) (hi : i ∈ I) : (F i).size = n := by
      have hi' := (mem i).mp hi
      change (best i).size + (best (n-i)).size = n
      rw [(sub i (by omega) (by omega)).1,(sub (n-i) (by omega) (by omega)).1]
      omega
    obtain ⟨a,ha,hmax⟩ := exists_max_image I (fun i => (F i).cost)
      ⟨1,(mem 1).mpr (by omega)⟩
    refine ⟨F a,spec a ha,?_⟩
    intro T ht
    cases T with
    | leaf => exact (h1 ht.symm).elim
    | fork u v =>
      have hu := u.size_pos
      have hv := v.size_pos
      have he := ht
      rw [Tree.size] at he
      have hi := (mem u.size).mpr (by omega)
      have hh := (sub u.size hu (by omega)).2 u rfl
      have hg := (sub (n-u.size) (by omega) (by omega)).2 v (by omega)
      refine le_trans ?_ (hmax u.size hi)
      change (Tree.fork u v).cost ≤ (F u.size).cost
      have hp : (Tree.fork u v).prob = (F u.size).prob := by
        rw [Tree.prob_size,Tree.prob_size,ht,spec _ hi]
      rw [Tree.cost,hp]
      exact add_le_add_left (add_le_add hh hg) _

def bestTree (n : ℕ) : Tree :=
  if hn : 0 < n then (peak_exists n hn).choose else Tree.leaf

def deficit (n : ℕ) := (bestTree n).cost

theorem peak_spec {n : ℕ} (hn : 0 < n) : Peak n (bestTree n) := by
  rw [bestTree,dite_eq_left hn]
  exact (peak_exists n hn).choose_spec

theorem deficit_zero : deficit 0 = 0 := rfl

theorem deficit_one : deficit 1 = 0 := by
  have he := (peak_spec Nat.one_pos).1
  unfold deficit
  cases hg : bestTree 1 with
  | leaf => rfl
  | fork a b =>
    rw [hg,Tree.size] at he
    have := a.size_pos
    have := b.size_pos
    omega

theorem cost_upper (T : Tree) : T.cost ≤ deficit T.size := (peak_spec T.size_pos).2 _ rfl

theorem add_component (z : ℕ) (T : Tree) : deficit z + T.cost ≤ deficit (z + T.size) := by
  rcases Nat.eq_zero_or_pos z with rfl | hp
  · rw [deficit_zero,zero_add,zero_add]; exact cost_upper T
  have he := cost_upper (Tree.fork (bestTree z) T)
  rw [Tree.size,(peak_spec hp).1,Tree.cost] at he
  exact (le_add_of_nonneg_right (Tree.prob_pos _).le).trans he

theorem deficit_split (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    deficit a + deficit b + (1/2:ℝ)^(a+b-1) ≤ deficit (a+b) := by
  have hu := cost_upper (Tree.fork (bestTree a) (bestTree b))
  rw [Tree.cost,Tree.prob_size,Tree.size,(peak_spec ha).1,(peak_spec hb).1] at hu
  exact hu

theorem best_split (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a+b ∧
      deficit n = deficit a + deficit b + (1/2:ℝ)^(n-1) := by
  have he := (peak_spec (n:=n) (by omega)).1
  cases hg : bestTree n with
  | leaf => rw [hg,Tree.size] at he; omega
  | fork u v =>
    rw [hg,Tree.size] at he
    refine ⟨u.size,v.size,u.size_pos,v.size_pos,he.symm,le_antisymm ?_ ?_⟩
    · conv_lhs => rw [deficit,hg,Tree.cost,Tree.prob_size,Tree.size,he]
      exact add_le_add_left (add_le_add (cost_upper u) (cost_upper v)) _
    · simpa only [he] using deficit_split _ _ u.size_pos v.size_pos

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset
noncomputable section

variable {i j : ℕ} {U V S W : Block} {h : History}

theorem alone_or_pair (hi : i ∈ U) (hc : U.card ≤ 2) :
    U = {i} ∨ ∃ j, i ≠ j ∧ U = {i,j} := by
  rcases cases_row hc with rfl|⟨a,rfl⟩|⟨a,b,ne,rfl⟩
  · simp at hi
  · rw [mem_singleton.mp hi]; exact Or.inl rfl
  · rcases mem_insert.mp hi with rfl|he
    · exact Or.inr ⟨b,ne,rfl⟩
    · rw [mem_singleton.mp he]; exact Or.inr ⟨a,ne.symm,pair_comm ..⟩

theorem free_product (hl : Legal 2 V h) (ne : i ≠ j) :
    vac (half V) h {i,j} ≤ free V h i * free V h j := by
  rcases certify hl {i,j} with hz | ⟨he,W,_,_,hp⟩
  · rw [hz]; exact mul_nonneg (free_range ..).1 (free_range ..).1
  have hx : 0 < vac (half V) h {i,j} := by rw [hp]; positivity
  have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
  have hi : i ∈ ({i,j} : Block) := mem_insert_self ..
  rw [free,free,vacancy_eq hl hi hx,vacancy_eq hl hj hx,he,prod_pair ne]

theorem covers_old (hl : Legal 2 V (U::h)) (hi : i ∈ U) :
    free V h i ≤ mass (half V).load (U::h) V - mass (half V).load h V := by
  obtain ⟨hv,hc⟩ := hl U (List.mem_cons_self ..)
  rw [free_change h hv]
  rcases alone_or_pair hi hc with rfl|⟨j,ne,rfl⟩
  · have he : free V ({i}::h) i = 0 :=
      vac_solo _ (singleton_subset_iff.mp hv) (mem_singleton_self _)
    simp [mass,he]
  · have hj : j ∈ ({i,j} : Block) := mem_insert_of_mem (mem_singleton_self _)
    have he : vac (half V) h {i,j} ≤ free V h j := vac_le _ _ (singleton_subset_iff.mpr hj)
    simp only [mass,sum_pair ne,free_joint h hv ne,free_joint_right h hv ne]
    linarith only [he]

theorem stay_free (V : Block) (h : History) (i : ℕ) (U : Block) :
    free V (U::h) i ≤ free V h i := by
  simp only [free,vac_load]
  exact sub_le_sub_left ((half V).feasible.mono h U i) _

theorem partial_gain {x : Load} (hx : Feasible x) (h : History) (U : Block)
    (hs : S ⊆ V) :
    mass x (U::h) S - mass x h S ≤ mass x (U::h) V - mass x h V := by
  simp only [mass,← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ => sub_nonneg.mpr (hx.mono h U i)

/-- The trees at active labels and the aggregate size of completed components. -/
structure Account (V : Block) (h : History) (W S : Block) (d : ℕ → Tree) (z : ℕ) :
    Prop where
  total : z + (∑ i ∈ S, (d i).size) = W.card + S.card
  bound : ∀ i ∈ S, free V h i ≤ (d i).prob
  paid : (W.card : ℝ) + mass (half V).load h S ≤
    mass (half V).load h V + (∑ i ∈ S, (d i).cost) + deficit z

variable {z : ℕ} {d : ℕ → Tree}

theorem Account.skip (r : Account V h W S d z) (hs : S ⊆ V) (U : Block) :
    Account V (U::h) W S d z := by
  refine ⟨r.total,fun i hi => (stay_free _ _ _ _).trans (r.bound i hi),?_⟩
  linarith only [r.paid,partial_gain (half V).feasible h U hs]

theorem Account.retire (r : Account V h W (insert i S) d z) (hl : Legal 2 V (U::h))
    (hi : i ∈ U) (hn : i ∉ W) (ho : i ∉ S) (hd : Disjoint S U) :
    Account V (U::h) (insert i W) S d (z+(d i).size) := by
  refine ⟨?_,fun t ht => (stay_free _ _ _ _).trans (r.bound t (mem_insert_of_mem ht)),?_⟩
  · have ht := r.total
    rw [sum_insert ho,card_insert_of_notMem ho] at ht
    rw [card_insert_of_notMem hn]; omega
  have he : mass (half V).load (U::h) S = mass (half V).load h S :=
    sum_congr rfl (fun _ ht => (half V).feasible.stay h U _ (disjoint_left.mp hd ht))
  have ha := covers_old hl hi
  rw [free,vac_load] at ha
  have hp := r.paid
  have hm : mass (half V).load h (insert i S) = (half V).load h i +
      mass (half V).load h S := sum_insert ho
  rw [hm,sum_insert ho] at hp
  rw [he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  linarith only [hp,ha,add_component z (d i)]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset
noncomputable section

variable {i j z : ℕ} {V U W S : Block} {h : History} {d : ℕ → Tree}

theorem raising_sum {α : Type} [AddCommMonoid α] (f : Tree → α) (d : ℕ → Tree)
    (i : ℕ) (hj : j ∈ S) :
    (∑ t ∈ S, f (raiseAt d j i t)) =
      f (Tree.fork (d j) (d i)) + ∑ t ∈ S.erase j, f (d t) := by
  rw [← add_sum_erase S _ hj,raiseAt,ite_eq_left rfl]
  apply congrArg (f (Tree.fork (d j) (d i)) + ·)
  apply sum_congr rfl
  intro t ht
  rw [raiseAt,ite_eq_right (mem_erase.mp ht).1]

theorem pair_budget (h : History) (hv : ({i,j} : Block) ⊆ V) (ne : i ≠ j)
    (ho : i ∉ S) (hj : j ∈ S) :
    mass (half V).load ({i,j}::h) V - mass (half V).load h V +
      free V ({i,j}::h) j =
      1 + mass (half V).load ({i,j}::h) S - mass (half V).load h (insert i S) := by
  have hr : mass (half V).load ({i,j}::h) S - mass (half V).load h S =
      mass (half V).load ({i,j}::h) {j} - mass (half V).load h {j} := by
    have ht : mass (half V).load ({i,j}::h) (S.erase j) = mass (half V).load h (S.erase j) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hn,he⟩ := mem_erase.mp ht
      apply (half V).feasible.stay
      simp [hn,show t ≠ i from fun heq => ho (heq ▸ he)]
    unfold mass at ht ⊢
    rw [← add_sum_erase S _ hj,ht,← add_sum_erase S ((half V).load h) hj,
      sum_singleton,sum_singleton]
    ring
  have hi : free V ({i,j}::h) i = free V ({i,j}::h) j :=
    (free_joint _ hv ne).trans (free_joint_right _ hv ne).symm
  have hm := mass_stay (S:={i,j}) ((half V).feasible.stay h {i,j}) hv
  simp only [mass,sum_pair ne] at hm
  simp only [mass,sum_singleton] at hr
  simp only [free,vac_load] at hi
  rw [free,vac_load]
  unfold mass
  rw [sum_insert ho]
  linarith only [hm,hr,hi]

theorem Account.combine (r : Account V h W (insert i S) d z) (hl : Legal 2 V ({i,j}::h))
    (ne : i ≠ j) (hn : i ∉ W) (ho : i ∉ S) (hj : j ∈ S) :
    Account V ({i,j}::h) (insert i W) S (raiseAt d j i) z := by
  have hv := (hl _ (List.mem_cons_self ..)).1
  have hm : free V ({i,j}::h) j ≤ (Tree.fork (d j) (d i)).prob := by
    rw [free_joint_right h hv ne,Tree.prob,mul_comm (d j).prob]
    have hg : Legal 2 V h := fun A hA => hl A (List.mem_cons_of_mem _ hA)
    have hx := mul_le_mul (r.bound i (mem_insert_self ..)) (r.bound j (mem_insert_of_mem hj))
      (free_range ..).1 (d i).prob_pos.le
    exact div_le_div_of_nonneg_right ((free_product hg ne).trans hx) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have ht := r.total
    rw [sum_insert ho,← add_sum_erase S _ hj,card_insert_of_notMem ho] at ht
    rw [raising_sum Tree.size d i hj,Tree.size,card_insert_of_notMem hn]
    omega
  · intro t ht
    rw [raiseAt]
    split
    · rename_i he; subst t; exact hm
    · exact (stay_free _ _ _ _).trans (r.bound t (mem_insert_of_mem ht))
  · have ha := r.paid
    rw [sum_insert ho,← add_sum_erase S _ hj] at ha
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,raising_sum Tree.cost d i hj,Tree.cost]
    linarith only [ha,hm,pair_budget h hv ne ho hj]

theorem accounts (hl : Legal 2 V h) (hm : Matching h W) (hs : S ⊆ V) (hd : Disjoint W S) :
    ∃ d z, Account V h W S d z := by
  induction hm generalizing S with
  | nil =>
    refine ⟨fun _ => Tree.leaf,0,?_,?_,?_⟩
    · simp [Tree.size]
    · exact fun _ _ => (free_range ..).2
    · simp [mass,(half V).feasible.start,Tree.cost,deficit_zero]
  | @skip h W U _ ih =>
    obtain ⟨d,z,r⟩ := ih (fun A hA => hl A (List.mem_cons_of_mem U hA)) hs hd
    exact ⟨_,_,r.skip hs U⟩
  | @edge h W U i _ hi hn ih =>
    obtain ⟨ho,hw⟩ := disjoint_insert_left.mp hd
    obtain ⟨hv,hc⟩ := hl U (List.mem_cons_self ..)
    obtain ⟨d,z,r⟩ := ih (fun A hA => hl A (List.mem_cons_of_mem U hA))
      (insert_subset (hv hi) hs) (disjoint_insert_right.mpr ⟨hn,hw⟩)
    by_cases he : Disjoint S U
    · exact ⟨_,_,r.retire hl hi hn ho he⟩
    rcases alone_or_pair hi hc with rfl|⟨j,ne,rfl⟩
    · simp [ho] at he
    have hj : j ∈ S := by simpa [disjoint_insert_right,ho] using he
    exact ⟨_,_,r.combine hl ne hn ho hj⟩

theorem all_sizes (hl : Legal 2 V h) (hm : Matching h W) :
    (W.card : ℝ) ≤ mass (half V).load h V + deficit W.card := by
  obtain ⟨d,z,r⟩ := accounts hl hm (empty_subset V) (disjoint_empty_right W)
  have he : z = W.card := by simpa using r.total
  simpa only [he,mass,sum_empty,add_zero] using r.paid

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def rate (n : ℕ) : ℝ := 1 - deficit n / n

theorem Tree.cost_bound (T : Tree) : T.cost + 1 ≤ T.size := by
  induction T with
  | leaf => simp [Tree.size,Tree.cost]
  | fork a b ha hb =>
    rw [Tree.cost,Tree.size,Nat.cast_add]
    have hp : (Tree.fork a b).prob ≤ 1 := by
      rw [Tree.prob_size]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [ha,hb,hp]

theorem rate_mul {n : ℕ} (hn : 0 < n) : rate n * n = n - deficit n := by
  rw [rate,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]

theorem rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n := by
  have ht := (bestTree n).cost_bound
  rw [(peak_spec hn).1] at ht
  apply pos_of_mul_pos_left _ (Nat.cast_nonneg (α:=ℝ) n)
  rw [rate_mul hn,deficit]
  linarith only [ht]

theorem size_guarantee {V W : Block} {h : History} {n : ℕ}
    (hn : 0 < n) (hl : Legal 2 V h) (hs : Size n h) (hm : Matching h W) :
    rate n * W.card ≤ mass (half V).load h V := by
  obtain ⟨U,hu,he⟩ := hs.2
  have ht := all_sizes hl hu
  rw [he] at ht
  have hw : (W.card : ℝ) ≤ n := by exact_mod_cast hs.1 W hm
  exact (mul_le_mul_of_nonneg_left hw (rate_pos hn).le).trans
    ((rate_mul hn).le.trans (sub_le_iff_le_add.mpr ht))

/-- Sharp ratio at a prescribed maximum matching size. The upper bound
uses only trees, so also holds for any promises containing these tests. -/
theorem exact_size_window {V : Block} {m n : ℕ} {p : History → Prop}
    (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m)
    (allow : ∀ h, h.length = m → Both ((bestTree n).height + 1) 2 V h → Size n h → p h)
    (protect : ∀ h, h.length = m → Legal 2 V h → p h → Size n h) :
    IsGreatest (achievable V m p) (rate n) := by
  refine ⟨⟨half V,fun h W he hl hp hm =>
    size_guarantee hn hl (protect h he hl hp) hm⟩,?_⟩
  intro c hc
  have hs := (peak_spec hn).1
  have hu := upper_value hc (bestTree n) (hs.trans_le hv) (hs.trans_le ht)
    (Nat.lt_succ_self _) (by rw [hs]; exact allow)
  rw [hs] at hu
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
  rw [rate_mul hn,deficit]
  exact le_sub_iff_add_le.mpr hu

theorem exact_size {V : Block} {m n : ℕ} (hn : 0 < n) (hv : n ≤ V.card) (ht : n ≤ m) :
    IsGreatest (achievable V m (Size n)) (rate n) :=
  exact_size_window hn hv ht (fun _ _ _ hs => hs) (fun _ _ _ hs => hs)

theorem exact_perfect {V : Block} {m : ℕ} (hv : 0 < V.card) (ht : V.card ≤ m) :
    IsGreatest (achievable V m (fun h => Matching h V)) (rate V.card) := by
  apply exact_size_window hv le_rfl ht
  · intro h _ hl hs
    obtain ⟨W,hw,he⟩ := hs.2
    rwa [← eq_of_subset_of_card_le (subset_matching hl.1 hw) he.ge]
  · intro h _ hl hm
    exact ⟨fun W hw => card_le_card (subset_matching hl hw),V,hm,rfl⟩

end
end DegreeGap.Duel
