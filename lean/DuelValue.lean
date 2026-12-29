import DuelTree

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {Z V S : Block} {i j k : ℕ} {P : RandomPolicy Z}
  {x : Board} {e : Mix Board} {d : ℕ → Tree}

theorem play_gap (P : RandomPolicy Z) (x : Board) (i : ℕ) {a b : ℕ}
    (ha : a ∉ x.retired) (hb : b ∉ x.retired) :
    gap P (x.play i a b) = vac P ({a,b} :: x.h) {b} + gap P x := by
  change (∑ t ∈ insert b x.retired, vac P ({a,b}::x.h) {t}) = _
  rw [sum_insert hb]
  apply congrArg (vac P ({a,b}::x.h) {b} + ·)
  apply sum_congr rfl
  intro t ht
  have he : t ≠ a := fun he => ha (he ▸ ht)
  have hf : t ≠ b := fun hf => hb (hf ▸ ht)
  exact vac_miss _ _ (by simp [he,hf])

theorem gap_test (P : RandomPolicy Z) (r : Ready k V (insert i (insert j S)) d x)
    (ne : i ≠ j) :
    gap P x + tests P {i,j} x / 2 ≤
    (gap P (Board.left i j x) + gap P (Board.right i j x))/2 := by
  have ha := r.spare i (mem_insert_self ..)
  have hb := r.spare j (mem_insert_of_mem (mem_insert_self ..))
  rw [Board.left,Board.right,play_gap P x i ha hb,play_gap P x i hb ha,
    pair_comm (x.cell j) (x.cell i)]
  simp only [tests,Board.labels,image_insert,image_singleton]
  linarith only [vac_discard P x.h (r.diff ne)]

theorem Forest.loss_step (r : Forest k V P (insert i (insert j S)) d e) (ne : i ≠ j) :
    e.mean (gap P) + (Tree.fork (d i) (d j)).prob ≤
      (branchPair e i j).mean (gap P) := by
  have hs := r.joint {i,j} (insert_subset_insert i (singleton_subset_iff.mpr (mem_insert_self ..)))
  rw [due,prod_pair ne] at hs
  have he := e.transfer (Board.left i j) (Board.right i j)
    (fun x => gap P x + tests P {i,j} x / 2) (gap P)
    (fun x hx => gap_test P (r.safe x hx) ne)
  rw [e.add,e.divide] at he
  rw [Tree.prob,branchPair]
  exact (add_le_add_right (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)) _).trans he

/-- Merge the specified fresh positions into a single active tree, keeping
the joint bound on all other active positions, including earlier subtrees. -/
theorem grow (T : Tree) {A B : Block} (hc : A.card = T.size) (hd : Disjoint A B)
    (hk : T.height ≤ k) (hf : ∀ i ∈ A, d i = Tree.leaf) (r : Forest k V P (A ∪ B) d e) :
    ∃ i ∈ A, ∃ d' e', Forest k V P (insert i B) d' e' ∧
      d' i = T ∧ (∀ j ∈ B, d' j = d j) ∧
      e.mean (gap P) + T.cost ≤ e'.mean (gap P) := by
  induction T generalizing A B d e with
  | leaf =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    refine ⟨i,mem_singleton_self _,d,e,?_,hf i (mem_singleton_self _),fun _ _ => rfl,?_⟩
    · simpa using r
    · simp [Tree.cost]
  | fork u v ihu ihv =>
    rw [Tree.size] at hc
    rw [Tree.height] at hk
    obtain ⟨L,hl,hlc⟩ := exists_subset_card_eq (show u.size ≤ A.card by omega)
    let R := A \ L
    have he : L ∪ R = A := (union_comm ..).trans (sdiff_union_of_subset hl)
    have hr : R ⊆ A := sdiff_subset
    have hrC : R.card = v.size := by
      rw [show R = A \ L from rfl,card_sdiff_of_subset hl]; omega
    have hrL : Disjoint R L := sdiff_disjoint
    have hlb : Disjoint L (R ∪ B) :=
      disjoint_union_right.mpr ⟨hrL.symm,hd.mono_left hl⟩
    have r₁ : Forest k V P (L ∪ (R ∪ B)) d e := by rwa [← union_assoc,he]
    obtain ⟨i,hi,d₁,e₁,r₁',hiu,h₁,g₁⟩ :=
      ihu hlc hlb (by omega) (fun i h => hf i (hl h)) r₁
    have hn : i ∉ R := disjoint_right.mp hrL hi
    have hRb : Disjoint R (insert i B) :=
      disjoint_insert_right.mpr ⟨hn,hd.mono_left hr⟩
    have r₂ : Forest k V P (R ∪ insert i B) d₁ e₁ := by rwa [union_insert]
    have fresh : ∀ j ∈ R, d₁ j = Tree.leaf :=
      fun j hj => (h₁ j (mem_union_left _ hj)).trans (hf j (hr hj))
    obtain ⟨j,hj,d₂,e₂,r₂',hjv,h₂,g₂⟩ := ihv hrC hRb (by omega) fresh r₂
    have ne : i ≠ j := fun hij => hn (hij.symm ▸ hj)
    have hi' := disjoint_left.mp hd (hl hi)
    have hj' := disjoint_left.mp hd (hr hj)
    have hu := (h₂ i (mem_insert_self ..)).trans hiu
    have hh : (Tree.fork (d₂ i) (d₂ j)).height ≤ k := by rw [hu,hjv,Tree.height]; exact hk
    rw [insert_comm j i] at r₂'
    have g₃ := r₂'.loss_step ne
    refine ⟨i,hl hi,raiseAt d₂ i j,branchPair e₂ i j,r₂'.merge hi' hj' ne hh,?_,?_,?_⟩
    · rw [raiseAt,ite_eq_left rfl,hu,hjv]
    · intro t ht
      rw [raiseAt,ite_eq_right (fun he : t = i => hi' (he ▸ ht)),h₂ t (mem_insert_of_mem ht),
        h₁ t (mem_union_right _ ht)]
    · rw [hu,hjv] at g₃
      rw [Tree.cost]
      linarith only [g₁,g₂,g₃]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {Z V : Block} {x : Board} {k i : ℕ} {d : ℕ → Tree}

def start : Board := ⟨[],∅,id⟩

theorem forest_start (k : ℕ) (V : Block) (P : RandomPolicy Z) :
    Forest k V P V (fun _ => Tree.leaf) (Mix.point start) := by
  constructor
  · intro x hx
    change x = start at hx
    subst x
    refine ⟨⟨by simp [start,Legal],by simp [start,Offline,visits]⟩,.nil,
      empty_subset _,rfl,by simp [start],fun _ h => h,fun i _ => notMem_empty _,
      fun _ _ => le_rfl,fun _ _ _ _ he => he⟩
  · intro T _
    change due (fun _ => Tree.leaf) T ≤ vac P [] (start.labels T)
    simp [due,Tree.prob,vac_start]

theorem finish_now (P : RandomPolicy Z) (r : Ready k V {i} d x)
    (hk : (d i).height < k) :
    ∃ h : History, h.length = V.card ∧ Both k 2 V h ∧ Matching h V ∧
      mass P.load h V + gap P x ≤ V.card := by
  let a := x.cell i
  have ha : a ∈ V := r.belongs i (mem_singleton_self i)
  have hn : a ∉ x.retired := r.spare i (mem_singleton_self i)
  have hv : visits x.h a < k := (r.depth i (mem_singleton_self _)).trans_lt hk
  have hc := r.count
  rw [card_singleton] at hc
  have he : insert a x.retired = V := eq_of_subset_of_card_le (insert_subset ha r.inside)
    (by rw [card_insert_of_notMem hn,hc])
  have hm : Matching ({a}::x.h) V := by
    rw [← he]
    exact .edge r.taken (mem_singleton_self _) hn
  refine ⟨{a}::x.h,by rw [List.length_cons,r.time,hc],?_,hm,?_⟩
  · constructor
    · intro U hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨singleton_subset_iff.mpr ha,by simp⟩
      · exact r.ok.1 U hu
    · intro t
      rw [visits]
      split
      · rename_i ht; rw [mem_singleton.mp ht]; exact hv
      · exact r.ok.2 t
  · have hb : gap P x ≤ ∑ t ∈ V, vac P ({a}::x.h) {t} := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (f:=fun t => vac P ({a}::x.h) {t}) r.inside ?_)
      · apply sum_le_sum
        intro t ht
        have ht' : t ≠ a := fun he => hn (he ▸ ht)
        exact (vac_miss _ _ (by simp [ht'] : Disjoint ({t} : Block) {a})).symm.le
      · intro t _ _
        rw [vac_load]
        exact sub_nonneg.mpr (P.feasible.hi _ _)
    simp only [vac_load,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hb
    unfold mass
    linarith only [hb]

/-- Every full binary tree supplies a perfect input against every policy.
The bound on appearances counts the last singleton as well. -/
theorem tree_obstruction (P : RandomPolicy Z) (T : Tree) (hc : V.card = T.size)
    (hk : T.height < k) :
    ∃ h : History, h.length = V.card ∧ Both k 2 V h ∧ Matching h V ∧
      mass P.load h V + T.cost ≤ V.card := by
  have r : Forest k V P (V ∪ ∅) (fun _ => Tree.leaf) (Mix.point start) := by
    rw [union_empty]; exact forest_start k V P
  obtain ⟨i,_,d,e,f,he,_,hg⟩ := grow T hc (disjoint_empty_right V) hk.le (fun _ _ => rfl) r
  obtain ⟨x,hx,hg'⟩ := e.witness (gap P)
  have hu : (Mix.point start).mean (gap P) = 0 := by
    change gap P start = 0
    simp [gap,start]
  obtain ⟨h,hl,hb,hm,ha⟩ := finish_now P (f.safe x hx) (by rwa [he])
  exact ⟨h,hl,hb,hm,by linarith only [ha,hg,hg',hu]⟩

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def digit (j : ℕ) : ℝ := (1/2:ℝ)^(2^(j+1)+j : ℕ)

theorem penalty_sum (n s : ℕ) :
    penalty n (level s) = ∑ j ∈ range n, level (s+j+1) * (1/2:ℝ)^(j+1) := by
  induction n generalizing s with
  | zero => simp [penalty]
  | succ n ih =>
    have ha : level s^2/2 = level (s+1) := rfl
    rw [penalty,ha,ih,sum_range_succ',sum_div]
    rw [add_comm (level s^2/4)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro j _
      rw [show s+1+j+1=s+(j+1)+1 by omega,pow_succ (1/2:ℝ) (j+1)]
      ring
    · simp only [level]
      ring

theorem digit_eq (j : ℕ) :
    digit j = level (j+1) * (1/2:ℝ)^(j+1) := by
  have hp : 0 < (2:ℕ)^(j+1) := by positivity
  rw [digit,level_power,← pow_add,show (2:ℕ)^(j+1)-1+(j+1) = 2^(j+1)+j by omega]

theorem closed_form (k : ℕ) : target k =
    1 - ∑ j ∈ range (k-1), (1/2:ℝ)^(2^(j+1)+j : ℕ) := by
  have he := penalty_sum (k-1) 0
  simp only [Nat.zero_add,← digit_eq,show level 0 = 1 from rfl] at he
  rw [target,he]
  rfl

theorem next_penalty (n : ℕ) : penalty (n+1) 1 = penalty n 1 + digit n := by
  have h0 := penalty_sum n 0
  have h1 := penalty_sum (n+1) 0
  simp only [Nat.zero_add,← digit_eq,show level 0 = 1 from rfl] at h0 h1
  rw [h1,h0,sum_range_succ]

theorem scaled_digit (n : ℕ) : (2:ℝ)^(n+1)*digit n = level (n+1) := by
  rw [digit_eq,mul_left_comm,← mul_pow]
  norm_num

theorem balanced_cost (s : ℕ) : (Tree.balanced s).cost = (2:ℝ)^s * penalty s 1 := by
  induction s with
  | zero => simp [Tree.balanced,Tree.cost,penalty]
  | succ s ih =>
    rw [Tree.balanced,Tree.cost,ih]
    have he : (Tree.fork (Tree.balanced s) (Tree.balanced s)).prob = level (s+1) :=
      Tree.balanced_prob (s+1)
    rw [he,next_penalty,mul_add,scaled_digit,pow_succ]
    ring

theorem tournament {Z V : Block} (P : RandomPolicy Z) (s : ℕ) (hs : V.card = 2^s) :
    ∃ h : History, h.length = V.card ∧ Both (s+1) 2 V h ∧ Matching h V ∧
      mass P.load h V ≤ target (s+1) * V.card := by
  obtain ⟨h,hl,hb,hm,hw⟩ := tree_obstruction (V:=V) (k:=s+1) P (Tree.balanced s)
    (hs.trans (Tree.balanced_size s).symm) (by rw [Tree.balanced_height]; omega)
  refine ⟨h,hl,hb,hm,?_⟩
  rw [balanced_cost,hs,Nat.cast_pow,Nat.cast_ofNat] at hw
  rw [target,Nat.add_sub_cancel,hs,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hw]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {A V W : Block} {h : History} {k n : ℕ}

theorem subset_matching (hl : Legal 2 A h) (hm : Matching h W) : W ⊆ A := by
  induction hm with
  | nil => exact empty_subset _
  | @skip h W U _ ih => exact ih (fun u hu => hl u (List.mem_cons_of_mem U hu))
  | @edge h W U i _ hi _ ih =>
    exact insert_subset ((hl _ (List.mem_cons_self ..)).1 hi)
      (ih (fun u hu => hl u (List.mem_cons_of_mem U hu)))

theorem no_access {x : Load} (hx : Feasible x) (hl : Legal 2 A h) (hs : A ⊆ V) :
    mass x h V = mass x h A := by
  symm
  apply sum_subset hs
  intro i _ hi
  induction h with
  | nil => exact hx.start i
  | cons U h ih =>
    have ho : i ∉ U := fun he => hi ((hl U (List.mem_cons_self ..)).1 he)
    rw [hx.stay h U i ho]
    exact ih (fun u hu => hl u (List.mem_cons_of_mem U hu))

theorem pad_rows {x : Load} (hx : Feasible x) (hl : Both k 2 A h) (hm : Matching h A)
    (m : ℕ) :
    ∃ H : History, H.length = h.length+m ∧ Both k 2 A H ∧ Matching H A ∧
      mass x H A = mass x h A := by
  induction m with
  | zero => exact ⟨h,rfl,hl,hm,rfl⟩
  | succ m ih =>
    obtain ⟨H,ht,hb,hM,he⟩ := ih
    refine ⟨∅::H,by rw [List.length_cons,ht,Nat.add_assoc],?_,.skip _ hM,?_⟩
    · constructor
      · intro U hu
        rcases List.mem_cons.mp hu with rfl|hu
        · simp
        · exact hb.1 _ hu
      · intro i
        simpa only [visits,notMem_empty,ite_false] using hb.2 i
    · refine Eq.trans ?_ he
      exact sum_congr rfl fun i _ => hx.stay _ _ _ (notMem_empty i)

def Size (n : ℕ) (h : History) : Prop :=
  (∀ W, Matching h W → W.card ≤ n) ∧ ∃ W, Matching h W ∧ W.card = n

theorem padded_tree (P : RandomPolicy V) (T : Tree) (hv : T.size ≤ V.card)
    (ht : T.size ≤ n) (hk : T.height < k) :
    ∃ h : History, h.length = n ∧ Both k 2 V h ∧ Size T.size h ∧
      mass P.load h V + T.cost ≤ T.size := by
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq hv
  obtain ⟨h,hl,hb,hm,hu⟩ := tree_obstruction P T ha hk
  obtain ⟨H,he,hB,hM,hv'⟩ := pad_rows P.feasible hb hm (n-T.size)
  refine ⟨H,by rw [he,hl,ha,Nat.add_sub_of_le ht],⟨?_,hB.2⟩,⟨?_,A,hM,ha⟩,?_⟩
  · intro U hU
    exact ⟨(hB.1 U hU).1.trans hs,(hB.1 U hU).2⟩
  · intro W hw
    exact (card_le_card (subset_matching hB.1 hw)).trans ha.le
  · rw [no_access P.feasible hB.1 hs,hv']
    rwa [ha] at hu

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

/-- Ratios in a fixed universe with the number of arrivals known.
The predicate describes all other promises made before the run. -/
def achievable (V : Block) (n : ℕ) (p : History → Prop) : Set ℝ :=
  {c | ∃ P : RandomPolicy V, ∀ h W, List.length h = n → Legal 2 V h → p h →
    Matching h W → c * W.card ≤ mass P.load h V}

theorem upper_value {V : Block} {n k : ℕ} {p : History → Prop}
    {c : ℝ} (hc : c ∈ achievable V n p) (T : Tree)
    (hv : T.size ≤ V.card) (ht : T.size ≤ n) (hk : T.height < k)
    (allow : ∀ h, List.length h = n → Both k 2 V h → Size T.size h → p h) :
    c * T.size + T.cost ≤ T.size := by
  obtain ⟨P,hP⟩ := hc
  obtain ⟨h,hl,hb,hs,hu⟩ := padded_tree P T hv ht hk
  obtain ⟨W,hw,he⟩ := hs.2
  have hr := hP h W hl hb.1 (allow h hl hb hs) hw
  rw [he] at hr
  exact (add_le_add_left hr _).trans hu

theorem upper_balanced {V : Block} {s n : ℕ} {p : History → Prop} {c : ℝ}
    (hc : c ∈ achievable V n p) (hv : 2^s ≤ V.card) (ht : 2^s ≤ n)
    (allow : ∀ h, List.length h = n → Both (s+1) 2 V h → Size (2^s) h → p h) :
    c ≤ target (s+1) := by
  have hu := upper_value (k:=s+1) hc (Tree.balanced s)
    (by rwa [Tree.balanced_size]) (by rwa [Tree.balanced_size])
    (by rw [Tree.balanced_height]; omega) (by rwa [Tree.balanced_size])
  rw [Tree.balanced_size,Nat.cast_pow,Nat.cast_ofNat,balanced_cost] at hu
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^s)
  rw [target,Nat.add_sub_cancel]
  linarith only [hu]

/-- Full sharp result for an offline cap with online degree at most two,
including policies chosen separately for each known universe and horizon. -/
theorem exact_integral_pairs (s : ℕ) : IsGreatest (Rand (s+1) 2) (target (s+1)) := by
  refine ⟨target_mem _,?_⟩
  intro c hc
  let V := range (2^s)
  obtain ⟨P,hP⟩ := hc V V.card
  obtain ⟨h,hl,hb,hm,hu⟩ := tournament P s (show V.card = 2^s from card_range _)
  have hp : 0 < V.card := by rw [show V.card = 2^s from card_range _]; positivity
  exact le_of_mul_le_mul_right ((hP h V hl hb hm).trans hu) (by exact_mod_cast hp)

/-- Any intermediate promise containing all small perfect obstructions
with padding and covered by either cap or rank has the same optimum. -/
theorem exact_window {V : Block} {s n : ℕ} {p : History → Prop}
    (hv : 2^s ≤ V.card) (ht : 2^s ≤ n)
    (allow : ∀ h, List.length h = n → Both (s+1) 2 V h → Size (2^s) h → p h)
    (protect : ∀ h, List.length h = n → Legal 2 V h → p h → Offline (s+1) h ∨ Ranked (s+1) h) :
    IsGreatest (achievable V n p) (target (s+1)) := by
  refine ⟨⟨half V,fun h W hl he hp hm => ?_⟩,fun _ hc => upper_balanced hc hv ht allow⟩
  exact uniform_guarantee (by omega) he (protect h hl he hp) hm

theorem exact_union {V : Block} {s n : ℕ} (hv : 2^s ≤ V.card) (ht : 2^s ≤ n) :
    IsGreatest (achievable V n (fun h => Offline (s+1) h ∨ Ranked (s+1) h))
      (target (s+1)) :=
  exact_window hv ht (fun _ _ hb _ => Or.inl hb.2) (fun _ _ _ hp => hp)

theorem exact_bounds {V : Block} {s n K R : ℕ} (hv : 2^s ≤ V.card) (ht : 2^s ≤ n)
    (hk : s+1 ≤ K) (hr : 2^s ≤ R)
    (tight : K ≤ s+1 ∨ V.card < 2^(s+1) ∨ n < 2^(s+1) ∨ R < 2^(s+1)) :
    IsGreatest (achievable V n
      (fun h => Offline K h ∧ ∀ W, Matching h W → W.card ≤ R)) (target (s+1)) := by
  apply exact_window hv ht
  · intro h _ hb hs
    exact ⟨fun i => (hb.2 i).trans hk,fun W hw => (hs.1 W hw).trans hr⟩
  · intro h he hl hp
    rcases tight with ha|ha|ha|ha
    · exact Or.inl fun i => (hp.1 i).trans ha
    · exact Or.inr (Ranked.by_labels hl ha)
    · exact Or.inr (Ranked.by_length (he.trans_lt ha))
    · exact Or.inr fun W hw => (hp.2 W hw).trans_lt ha

end
end DegreeGap.Duel
