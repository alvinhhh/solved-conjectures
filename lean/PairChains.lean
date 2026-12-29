import PairStationary

/-! A family of finite adversaries. Label numbers below n are the unused
tail of a chain. Their weights are chosen before quantifying over policies. -/
namespace DegreeGap.Pair
open Caps Finset
noncomputable section

def surplus (b : ℝ) (w : Vector) (x : Load) (h : History) (V W : Block) :=
  2*b*earned w x h V - (2*b-1)*(∑ i ∈ W, w i)

structure Board (V : Block) (h : History) (W : Block) : Prop where
  allowed : Both 3 2 V h
  hit : Matching h W

structure Ready (V : Block) (h : History) (W : Block) (i n : ℕ) : Prop extends Board V h W where
  label : i ∈ V
  openSpot : i ∉ W
  young : visits h i ≤ 1
  index : n ≤ i
  tail : ∀ j, j < n → j ∈ V ∧ j ∉ W ∧ visits h j = 0

def End (b : ℝ) (w : Vector) (x : Load) (V : Block) (h : History) (W : Block)
    (m : ℕ) (budget : ℝ) : Prop :=
  ∃ (H : History) (A : Block), H.length = h.length + m ∧ (∃ front : History, H = front ++ h) ∧ Board V H A ∧ W ⊆ A ∧
    surplus b w x H V A ≤ surplus b w x h V W + budget

variable {b d e : ℝ} {w : Vector} {x : Load} {h : History} {V W U : Block} {i j m n : ℕ}

theorem End.weaken (a : End b w x V h W m d) (hle : d ≤ e) :
    End b w x V h W m e := by
  obtain ⟨H,A,hl,⟨D,hD⟩,hb,hs,hv⟩ := a
  exact ⟨H,A,hl,⟨D,hD⟩,hb,hs,by linarith only [hv,hle]⟩

theorem End.back (a : End b w x V (U::h) (insert i W) m d)
    (hle : surplus b w x (U::h) V (insert i W) - surplus b w x h V W + d ≤ e) :
    End b w x V h W (m+1) e := by
  obtain ⟨H,A,hl,⟨D,hD⟩,hb,hs,hv⟩ := a
  simp only [List.length_cons] at hl
  exact ⟨H,A,by omega,⟨D++[U],by simpa only [List.append_assoc,List.singleton_append] using hD⟩,
    hb,(subset_insert _ _).trans hs,by linarith only [hv,hle]⟩

theorem Board.pad (s : Board V h W) (hx : Feasible x) (b : ℝ) (w : Vector) (m : ℕ) :
    End b w x V h W m 0 := by
  induction m generalizing h with
  | zero => exact ⟨h,W,rfl,⟨[],rfl⟩,s,Subset.rfl,by simp⟩
  | succ m ih =>
    have hg : Board V (∅::h) W := by
      refine ⟨⟨?_,?_⟩,.skip _ s.hit⟩
      · intro U hu
        rcases List.mem_cons.mp hu with rfl|ha
        · simp
        · exact s.allowed.1 _ ha
      · intro i; simpa [visits] using s.allowed.2 i
    have hid : earned w x (∅::h) V = earned w x h V :=
      sum_congr rfl (fun i _ => congrArg (fun a => w i * a) (hx.stay h ∅ i (notMem_empty _)))
    obtain ⟨H,A,hl,⟨D,hD⟩,hb,hs,hv⟩ := ih hg
    simp only [List.length_cons] at hl
    unfold surplus at hv
    rw [hid] at hv
    exact ⟨H,A,by omega,⟨D++[∅],by simpa only [List.append_assoc,List.singleton_append] using hD⟩,
      hb,hs,hv⟩

theorem Board.play (s : Board V h W) (hi : i ∈ U) (hne : i ∉ W)
    (hs : U ⊆ V) (hc : U.card ≤ 2) (hv : ∀ j ∈ U, visits h j ≤ 2) :
    Board V (U::h) (insert i W) := by
  refine ⟨⟨?_,?_⟩,.edge s.hit hi hne⟩
  · intro A ha
    rcases List.mem_cons.mp ha with rfl|hl
    · exact ⟨hs,hc⟩
    · exact s.allowed.1 _ hl
  · intro j
    rw [visits]
    split
    · rename_i hj
      have h' := hv j hj
      omega
    · exact s.allowed.2 j

def amount (x : Load) (h : History) (U : Block) (i : ℕ) :=
  x (U::h) i - x h i

theorem row_income (hx : Feasible x) (w : Vector) (h : History) (hs : U ⊆ V) :
    earned w x (U::h) V - earned w x h V = ∑ j ∈ U, w j * amount x h U j := by
  let y : Load := fun H i => w i*x H i
  have stay : ∀ i ∉ U, y (U::h) i = y h i :=
    fun i hi => congrArg (fun a => w i * a) (hx.stay h U i hi)
  change mass y (U::h) V - mass y h V = _
  rw [mass_stay stay hs,mass,mass,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => (mul_sub _ _ _).symm

theorem surplus_step (hx : Feasible x) (w : Vector) (b : ℝ) (hs : U ⊆ V)
    (h : History) (hi : i ∉ W) :
    surplus b w x (U::h) V (insert i W) - surplus b w x h V W =
      2*b*(∑ j ∈ U, w j * amount x h U j) - (2*b-1)*w i := by
  rw [surplus,surplus,sum_insert hi,← row_income hx w h hs];ring

theorem pair_limit (hx : Feasible x) (h : History) (hne : i ≠ j) :
    amount x h {i,j} i + amount x h {i,j} j ≤ 1 := by
  have he := hx.budget h {i,j}
  rw [gain,mass,mass,sum_pair hne,sum_pair hne] at he
  unfold amount;linarith only [he]

theorem Board.finish (s : Board V h W) (hx : Feasible x) (hw : 0 ≤ w i)
    (hb : 0 ≤ b) (hi : i ∈ V) (hn : i ∉ W) (ha : visits h i ≤ 2) (m : ℕ) :
    End b w x V h W (m+1) (w i*(2*b*(1-x h i)-(2*b-1))) := by
  have hsub := singleton_subset_iff.mpr hi
  have hp := s.play (mem_singleton_self i) hn hsub (by simp)
    (fun j hj => (mem_singleton.mp hj).symm ▸ ha)
  apply (hp.pad hx b w m).back
  rw [surplus_step hx w b hsub h hn,sum_singleton,amount]
  linarith only [mul_le_mul_of_nonneg_left (hx.hi ({i}::h) i) (mul_nonneg hw hb)]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Caps Finset
noncomputable section

variable {b u a s z t : ℝ} {h : History} {V W : Block} {i n : ℕ}

theorem Ready.neq (r : Ready V h W i (n+1)) : i ≠ n := by
  have hd := r.index
  omega

theorem Ready.pair (r : Ready V h W i (n+1)) : ({i,n} : Block) ⊆ V :=
  insert_subset r.label (singleton_subset_iff.mpr (r.tail n (by omega)).1)

theorem Ready.seen (r : Ready V h W i (n+1)) : ∀ j ∈ ({i,n} : Block), visits h j ≤ 2 := by
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact r.young.trans (by decide)
  · exact (r.tail _ (by omega)).2.2.trans_le (by decide)

theorem Ready.swap (r : Ready V h W i (n+1)) :
    Ready V ({i,n}::h) (insert i W) n n := by
  obtain ⟨hn,hne,hz⟩ := r.tail n (by omega)
  refine ⟨r.toBoard.play (mem_insert_self _ _) r.openSpot r.pair (by simp [r.neq]) r.seen,
    hn,by simp [r.neq.symm,hne],?_,le_rfl,?_⟩
  · simp [visits,hz]
  intro j hj
  obtain ⟨ht,he,hv⟩ := r.tail j (by omega)
  have hji : j ≠ i := by have := r.index; omega
  exact ⟨ht,by simp [he,hji],by simp [visits,hji,hj.ne,hv]⟩

theorem Ready.hold (r : Ready V h W i (n+1)) :
    Board V ({i,n}::h) (insert n W) :=
  r.toBoard.play (mem_insert_of_mem (mem_singleton_self _)) (r.tail n (by omega)).2.1
    r.pair (by simp [r.neq]) r.seen

/-- At a split the same weight ratio works for both possible continuations. -/
structure SplitAt (n : ℕ) (u a s : ℝ) : Prop where
  band : a ∈ DegreeGap.Pair.band
  less : a < u
  pos : 0 < s
  bound : s ≤ 1
  balance : s*(a-stages n a) = u-a
  loss : stages (n+1) u = s*(a-1)

/-- An upper-bound construction of depth n only needs the first n cuts
to be inactive up to b. The limiting and finite roots both qualify. -/
structure Window (n : ℕ) (b : ℝ) : Prop where
  low : 1 ≤ b
  hi : b ≤ 2
  half : value (stages n) b ≤ 1/2

structure FiniteRoot (n : ℕ) (b : ℝ) : Prop where
  loc : b ∈ DegreeGap.Pair.band
  half : value (stages n) b = 1/2

theorem finite_exists (n : ℕ) : ∃ b, FiniteRoot n b := by
  have hc : ContinuousOn (value (stages n)) (Set.Icc 1 2) :=
    (stage_slope n).vcont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
  have h₂ := (stage_slope n).identity band_two
  have h₃ := mul_nonneg ((stage_slope n).vlo band_two) ((stage_slope n).range band_two).1
  have hu : (1:ℝ)/2 ∈ Set.Icc (value (stages n) 1) (value (stages n) 2) :=
    ⟨by simp [value], by linarith only [h₂,h₃]⟩
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc hu
  exact ⟨b,⟨hb.1,by linarith only [hb.2]⟩,he⟩

theorem FiniteRoot.unique (g : FiniteRoot n b) {c : ℝ} (f : FiniteRoot n c) : b = c := by
  rcases lt_trichotomy b c with hl|he|hr
  · linarith only [g.half,f.half,(stage_slope n).vinc g.loc f.loc hl]
  · exact he
  · linarith only [g.half,f.half,(stage_slope n).vinc f.loc g.loc hr]

theorem FiniteRoot.level (g : FiniteRoot n b) : stages n b = 2-b := by
  have he := (stage_slope n).identity g.loc
  rw [g.half] at he
  linarith only [he]

theorem FiniteRoot.low (g : FiniteRoot n b) : 5/3 ≤ b := by
  linarith only [g.level,((stage_slope n).range g.loc).2]

theorem FiniteRoot.window (g : FiniteRoot n b) : Window n b :=
  ⟨g.loc.1, by linarith only [g.level,((stage_slope n).range g.loc).1],g.half.le⟩

theorem Root.window (g : Root b) (n : ℕ) : Window n b :=
  ⟨g.loc.1,g.hi,((stage_slope n).compare envelope_slope (fun _ hy => below_envelope n hy)
    g.loc).trans_eq g.half⟩

theorem Window.loc (g : Window n b) : b ∈ band := ⟨g.low,by linarith only [g.hi]⟩

theorem Window.drop (g : Window (n+1) b) : Window n b :=
  ⟨g.low,g.hi,((stage_slope n).compare (stage_slope (n+1)) (fun _ hy => stage_inc n hy)
    g.loc).trans g.half⟩

theorem Window.raw (g : Window n b) (hu : u ∈ band) (hb : u ≤ b) :
    value (stages n) u ≤ 1/2 := by
  rcases hb.eq_or_lt with he|hl
  · exact he.symm ▸ g.half
  · exact ((stage_slope n).vinc hu g.loc hl).le.trans g.half

theorem Window.iterate (g : Window n b) (hu : u ∈ band) (hb : u ≤ b) :
    cut (stages n) u = value (stages n) u := min_eq_right (g.raw hu hb)

theorem Window.ratio_at (g : Window (n+1) b) (hu : 1 < u) (hb : u ≤ b) :
    ∃ a s, SplitAt n u a s := by
  have hu' : u ∈ band := ⟨hu.le,hb.trans g.loc.2⟩
  obtain ⟨a,ha,hl,he,hd⟩ := (stage_slope n).contact hu' hu
  have hp := (stage_slope n).pos ha
  let s := (u-a)/(a-stages n a)
  refine ⟨a,s,ha,he,div_pos (sub_pos.mpr he) hp,
    (div_le_iff₀ hp).mpr ?_,div_mul_cancel₀ _ hp.ne',?_⟩
  · linarith only [g.hi,hb,hl,(stage_slope n).room ha]
  · rw [stages,hd,g.drop.iterate ha (he.le.trans hb),value]
    unfold s
    ring

theorem SplitAt.quit (f : SplitAt n u a s) (hv : a ≤ z) (hc : z+t ≤ 2*b) (v : ℝ) :
    z+s*t-(2*b-1)*s + (v-z-(2*b-1)) ≤ max u v-stages (n+1) u-(2*b-1) := by
  rw [f.loss]
  linarith only [le_max_right u v,mul_le_mul_of_nonneg_left
    (show t ≤ 2*b-a by linarith only [hv,hc]) f.pos.le]

theorem SplitAt.go (f : SplitAt n u a s) (hv : z ≤ a) (hc : z+t ≤ 2*b)
    {v : ℝ} (he : v ≤ 2*b-t) (r : ℝ) :
    z+s*t-(2*b-1)+s*(max a v-stages n a-(2*b-1)) ≤
      max u r-stages (n+1) u-(2*b-1) := by
  have hm : t+max a v ≤ 2*b-z+a := by
    rcases le_total a v with h|h
    · rw [max_eq_right h];linarith only [he,hv]
    · rw [max_eq_left h];linarith only [hc]
  rw [f.loss]
  linarith only [mul_le_mul_of_nonneg_left hm f.pos.le, le_max_left u r, f.balance,
    mul_nonneg (sub_nonneg.mpr f.bound) (sub_nonneg.mpr hv)]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Caps Finset
noncomputable section

variable {b u a s r : ℝ} {n : ℕ}

def target (b : ℝ) (n : ℕ) (u r load : ℝ) : ℝ :=
  r*(max u (2*b*(1-load))-stages n u-(2*b-1))

/-- The weights of the tail may depend on the reference and current weight.
They are fixed independently of the load function, known horizon or history. -/
def Challenge (b : ℝ) (n : ℕ) (u r : ℝ) : Prop :=
  ∃ G : Vector, (∀ j, 0 ≤ G j) ∧
    ∀ (w : Vector), (∀ j < n, w j = G j) →
    ∀ x : Load, Feasible x → ∀ (V : Block) (h : History) (W : Block) (i : ℕ),
      Ready V h W i n → w i = r → End b w x V h W (n+1) (target b n u r (x h i))

theorem Window.terminal (g : Window n b) (hr : 0 ≤ r) (he : stages n u = 0) :
    Challenge b n u r := by
  refine ⟨fun _ => 0, fun _ => le_rfl,?_⟩
  intro w _ x hx V h W i hR hwi
  have hf := hR.toBoard.finish hx (show 0 ≤ w i by rw [hwi]; exact hr)
    (zero_le_one.trans g.loc.1) hR.label hR.openSpot (hR.young.trans (by decide)) n
  apply hf.weaken
  rw [target,he,hwi]
  apply mul_le_mul_of_nonneg_left _ hr
  linarith only [le_max_right u (2*b*(1-x h i))]

theorem Window.link (g : Window (n+1) b) (hr : 0 ≤ r) (f : SplitAt n u a s)
    (prev : Challenge b n a (r*s)) : Challenge b (n+1) u r := by
  obtain ⟨G,hg,ih⟩ := prev
  have hnew := mul_nonneg hr f.pos.le
  refine ⟨fun j => if j = n then r*s else G j, fun j => ?_,?_⟩
  · change 0 ≤ if j = n then r*s else G j
    split
    · exact hnew
    · exact hg j
  intro w hw x hx V h W i hR hwi
  have hwn : w n = r*s := by simpa using hw n (by omega)
  have hp : 0 ≤ 2*b := by linarith only [g.low]
  let U : Block := {i,n}
  let z := 2*b*amount x h U i
  let t := 2*b*amount x h U n
  have hc : z+t ≤ 2*b := by
    have hlim := pair_limit hx h hR.neq
    unfold z t U
    linarith only [mul_le_mul_of_nonneg_left hlim hp]
  rcases le_total a z with halt|go
  · have hy : visits (U::h) i ≤ 2 := by
      have hy' := hR.young
      rw [visits,ite_eq_left (show i ∈ U from mem_insert_self _ _)]
      omega
    have hstop := hR.hold.finish hx (show 0 ≤ w i by rw [hwi];exact hr)
      (zero_le_one.trans g.loc.1) hR.label
      (by simp [hR.neq,hR.openSpot]) hy n
    apply hstop.back
    rw [surplus_step hx w b hR.pair h (hR.tail n (by omega)).2.1,sum_pair hR.neq,
      hwi,hwn,target]
    have he := mul_le_mul_of_nonneg_left (f.quit halt hc (2*b*(1-x h i))) hr
    unfold z t U amount at he
    unfold amount
    linarith only [he]
  · have ht : ∀ j < n, w j = G j := by
      intro j hj
      simpa only [ite_eq_right hj.ne] using hw j (by omega)
    have hcont := ih w ht x hx V _ _ _ hR.swap hwn
    apply hcont.back
    rw [surplus_step hx w b hR.pair h hR.openSpot,sum_pair hR.neq,hwi,hwn,target,target]
    have he' : 2*b*(1-x (U::h) n) ≤ 2*b-t := by
      unfold t amount
      linarith only [mul_nonneg hp (hx.lo h n)]
    have he := mul_le_mul_of_nonneg_left (f.go go hc he' (2*b*(1-x h i))) hr
    unfold z t U at he
    linarith only [he]

theorem Window.chain (g : Window n b) (hu : 1 ≤ u) (hb : u ≤ b) (hr : 0 ≤ r) :
    Challenge b n u r := by
  induction n generalizing u r with
  | zero => exact g.terminal hr rfl
  | succ n ih =>
    rcases hu.eq_or_lt with he|he
    · subst u
      exact g.terminal hr (stage_slope _).base
    obtain ⟨a,s,hf⟩ := g.ratio_at he hb
    exact g.link hr hf (ih g.drop hf.band.1 (hf.less.le.trans hb) (mul_nonneg hr hf.pos.le))

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Caps Finset Filter
noncomputable section

variable {b c : ℝ} {w : Vector} {x : Load} {V : Block} {i j n : ℕ}

/-- The last singleton and any padding are included in the known horizon. -/
def Obstruction (b : ℝ) (n : ℕ) (w : Vector) (V : Block) (x : Load) : Prop :=
  ∃ (H : History) (W : Block), H.length = n+2 ∧ Board V H W ∧
    1 ≤ ∑ k ∈ W, w k ∧ surplus b w x H V W ≤ 2-b-stages n b

theorem opening_income (hx : Feasible x) (hi : i ∈ V) (hj : j ∈ V)
    (hne : i ≠ j) (hwi : w i = 1) (hwj : w j = 1) :
    earned w x [{i,j}] V = x [{i,j}] i + x [{i,j}] j := by
  have hsub : ({i,j} : Block) ⊆ V := insert_subset hi (singleton_subset_iff.mpr hj)
  have he := row_income hx w [] hsub
  have hz : earned w x [] V = 0 := by simp [earned,hx.start]
  rw [hz,sub_zero,sum_pair hne,hwi,hwj] at he
  simpa only [amount,hx.start,sub_zero,one_mul] using he

theorem Window.opener (g : Window n b) (hw : ∀ k, 0 ≤ w k) (hx : Feasible x)
    (ht : ∀ k < n, k ∈ V) (hi : i ∈ V) (hj : j ∈ V) (hni : n ≤ i)
    (hnj : n ≤ j) (hne : i ≠ j) (hwi : w i = 1) (hwj : w j = 1)
    (hle : x [{i,j}] j ≤ x [{i,j}] i)
    (hch : ∀ (h : History) (W : Block) (k : ℕ), Ready V h W k n → w k = 1 →
      End b w x V h W (n+1) (target b n b 1 (x h k))) :
    Obstruction b n w V x := by
  have hr : Ready V [{i,j}] {j} i n := by
    have he : Board V [] ∅ :=
      ⟨⟨by intro U h; simp at h, by intro k; simp [visits]⟩,.nil⟩
    refine ⟨he.play (mem_insert_of_mem (mem_singleton_self j)) (notMem_empty _)
      (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [hne]) (by simp [visits]),
      hi, by simp [hne],by simp [visits],hni,?_⟩
    intro k hk
    have hki : k ≠ i := by omega
    have hkj : k ≠ j := by omega
    exact ⟨ht k hk, by simp [hkj], by simp [visits,hki,hkj]⟩
  obtain ⟨H,A,hlen,_,ha,hs,hv⟩ := hch _ _ _ hr hwi
  have hwt : 1 ≤ ∑ k ∈ A, w k := by
    have hm : ∑ k ∈ ({j} : Block), w k ≤ ∑ k ∈ A, w k :=
      sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hw k)
    rwa [sum_singleton,hwj] at hm
  simp only [List.length_cons,List.length_nil] at hlen
  refine ⟨H,A,by omega,ha,hwt,hv.trans ?_⟩
  have he := opening_income hx hi hj hne hwi hwj
  have hc := pair_limit hx [] hne
  simp only [amount,hx.start,sub_zero] at hc
  have hp : 0 ≤ b := zero_le_one.trans g.loc.1
  rw [surplus,he,sum_singleton,hwj,target]
  rcases le_total b (2*b*(1-x [{i,j}] i)) with hb|hb
  · rw [max_eq_right hb]
    linarith only [mul_le_mul_of_nonneg_left hc hp,mul_le_mul_of_nonneg_left hle hp]
  · rw [max_eq_left hb]
    linarith only [mul_le_mul_of_nonneg_left hc hp]

theorem Window.fixed_weights (g : Window n b) :
    ∃ w : Vector, (∀ i, 0 ≤ w i) ∧ ∀ x, Feasible x →
      Obstruction b n w (range (n+2)) x := by
  obtain ⟨G,hg,hch⟩ := g.chain g.loc.1 le_rfl zero_le_one
  let w : Vector := fun j => if j < n then G j else 1
  have hw : ∀ i, 0 ≤ w i := by
    intro i;unfold w;split
    · exact hg i
    · exact zero_le_one
  refine ⟨w,hw,fun x hx => ?_⟩
  have hh := hch w (fun _ hi => ite_eq_left hi) x hx (range (n+2))
  have ht : ∀ k < n, k ∈ range (n+2) := fun _ hk => mem_range.mpr (by omega)
  have hi : n ∈ range (n+2) := mem_range.mpr (by omega)
  have hj : n+1 ∈ range (n+2) := mem_range.mpr (by omega)
  have hw₀ : w n = 1 := by simp [w]
  have hw₁ : w (n+1) = 1 := by simp [w]
  rcases le_total (x [{n,n+1}] (n+1)) (x [{n,n+1}] n) with hl|hl
  · exact g.opener hw hx ht hi hj le_rfl (by omega) (by omega) hw₀ hw₁ hl hh
  · rw [show ({n,n+1} : Block) = {n+1,n} from pair_comm ..] at hl
    exact g.opener hw hx ht hj hi (by omega) le_rfl (by omega) hw₁ hw₀ hl hh

theorem Root.upper (g : Root b) (hc : c ∈ Restricted 3) : c ≤ rate b := by
  by_contra! hh
  have hb : 0 < 2*b := by linarith only [g.low]
  have hp : 0 < 2*b*c-(2*b-1) := by
    rw [rate] at hh
    have hd : 1-c < 1/(2*b) := by linarith only [hh]
    linarith only [(lt_div_iff₀ hb).mp hd]
  have bound (n : ℕ) : 2*b*c-(2*b-1) ≤ 2-b-stages n b := by
    obtain ⟨w,hw,hf⟩ := (g.window n).fixed_weights
    obtain ⟨x,hx,he⟩ := hc (range (n+2)) (n+2) w hw
    obtain ⟨H,W,hl,hB,hW,hs⟩ := hf x hx
    have rate_ok := he H hl hB.allowed W hB.hit
    unfold surplus at hs
    linarith only [hs,mul_le_mul_of_nonneg_left hW hp.le,mul_le_mul_of_nonneg_left rate_ok hb.le]
  have hd := ge_of_tendsto' (tendsto_const_nhds.sub (stage_limit g.loc)) bound
  exact hp.not_ge (by simpa only [g.level,sub_self] using hd)

/-- The horizon is fixed in advance. The number of available labels may vary. -/
def AtLength (N : ℕ) : Set ℝ :=
  {d | ∀ (V : Block) (w : Vector), (∀ i, 0 ≤ w i) →
    ∃ x, Feasible x ∧ ∀ h : History, h.length = N → Legal 2 V h → promise w x h V d}

def WithCap (N K : ℕ) : Set ℝ :=
  {d | ∀ (V : Block) (w : Vector), (∀ i, 0 ≤ w i) →
    ∃ x, Feasible x ∧ ∀ h : History, h.length = N → Both K 2 V h → promise w x h V d}

theorem atLength_sub (N K : ℕ) : AtLength N ⊆ WithCap N K := by
  intro d h V w hw
  obtain ⟨x,hx,he⟩ := h V w hw
  exact ⟨x,hx,fun H hn hl => he H hn hl.1⟩

/-- All adversarial inputs use the same known set of n+2 labels, the
same horizon n+2, and at most three appearances of any label. -/
theorem FiniteRoot.table_upper (g : FiniteRoot n b)
    (hc : ∀ w : Vector, (∀ i, 0 ≤ w i) → ∃ x, Feasible x ∧ ∀ H : History,
      H.length = n+2 → Both 3 2 (range (n+2)) H → promise w x H (range (n+2)) c) :
    c ≤ rate b := by
  obtain ⟨w,hw,hf⟩ := g.window.fixed_weights
  obtain ⟨x,hx,he⟩ := hc w hw
  obtain ⟨H,W,hl,hB,hW,hs⟩ := hf x hx
  have ok := he H hl hB.allowed W hB.hit
  have hb : 0 < 2*b := by linarith only [g.low]
  rw [g.level] at hs
  unfold surplus at hs
  have hle : 2*b*c ≤ 2*b-1 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hW)
    linarith only [hs,mul_le_mul_of_nonneg_left ok hb.le]
  have hdiv : 1/(2*b) ≤ 1-c := (div_le_iff₀ hb).mpr (by linarith only [hle])
  unfold rate;linarith only [hdiv]

theorem FiniteRoot.upper (g : FiniteRoot n b) {k : ℕ} (hk : 3 ≤ k)
    (hc : c ∈ WithCap (n+2) k) : c ≤ rate b := by
  apply g.table_upper
  intro w hw
  obtain ⟨x,hx,he⟩ := hc (range (n+2)) w hw
  exact ⟨x,hx,fun H hl hB => he H hl ⟨hB.1,fun i => (hB.2 i).trans hk⟩⟩

theorem cap_three_sub {k : ℕ} (hk : 3 ≤ k) : Restricted k ⊆ Restricted 3 := by
  intro c h V n w hw
  obtain ⟨x,hx,he⟩ := h V n w hw
  exact ⟨x,hx,fun H hn hl => he H hn ⟨hl.1,fun i => (hl.2 i).trans hk⟩⟩

/-- Known offline weights, adversarial arrivals of at most two neighbors.
Every appearance cap of at least three has the unrestricted fractional optimum. -/
theorem exact_weighted_pairs :
    ∃ b, Root b ∧ (∀ a, Root a → a = b) ∧
      IsGreatest Unrestricted (rate b) ∧
      ∀ k, 3 ≤ k → IsGreatest (Restricted k) (rate b) := by
  obtain ⟨b,g⟩ := root_exists
  exact ⟨b,g,fun _ ha => ha.unique g,
    ⟨g.lower,fun _ hc => g.upper (unrestricted_sub 3 hc)⟩,
    fun k hk => ⟨unrestricted_sub k g.lower,fun _ hc => g.upper (cap_three_sub hk hc)⟩⟩

end
end DegreeGap.Pair

/-! A time-dependent error estimate. Each maximizing argument shrinks
the excess over one by at least half, with a matching estimate in the
coordinate (x-1)/x. -/
namespace DegreeGap.Pair
noncomputable section

def ratioCoord (x : ℝ) := (x-1)/x

structure Contact (L : Curve) (x t : ℝ) : Prop where
  loc : t ∈ band
  inner : 1 < t
  less : t < x
  high : advance L x = value L t*(x-t)
  short : t-1 ≤ x-t
  tall : ratioCoord x / 2 ≤ ratioCoord t

variable {L : Curve} {b x t y : ℝ}

theorem coord_nonneg (hx : 1 ≤ x) : 0 ≤ ratioCoord x :=
  div_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hx)

theorem coord_le (hx : 1 ≤ x) : ratioCoord x ≤ x-1 :=
  div_le_self (sub_nonneg.mpr hx) hx

theorem Slope.price_bound (h : Slope L) (hx : x ∈ band) :
    ratioCoord x ≤ value L x := by
  rw [ratioCoord,div_le_iff₀ (zero_lt_one.trans_le hx.1)]
  linarith only [h.identity hx,mul_nonneg (h.vlo hx) (h.range hx).1]

theorem Slope.balanced (h : Slope L) (hc : Chord (value L)) (hx : x ∈ band)
    (hp : 1 < x) (hu : ∀ y ∈ band, y ≤ x → cut L y = value L y) :
    ∃ t, Contact L x t := by
  obtain ⟨t,ht,hl,hr,he⟩ := h.contact hx hp
  have hh := h.tangent_bound hc.clip ht hl hr he
  rw [hu t ht hr.le,← mul_div_assoc] at hh
  have hshort := (div_le_iff₀ (sub_pos.mpr hr)).mp hh
  rw [hu t ht hr.le] at he
  have hd : t-1 ≤ x-t := by
    linarith only [hshort,h.identity ht,mul_nonneg (h.vlo ht) (h.range ht).1]
  refine ⟨t,ht,hl,hr,he,hd,?_⟩
  have hxp := zero_lt_one.trans hp
  have htp := zero_lt_one.trans hl
  unfold ratioCoord
  rw [div_div,div_le_div_iff₀ (mul_pos hxp (by norm_num)) htp]
  by_contra! hk
  let y := x-x*(t-1)
  have hy : t < y := by unfold y;linarith only [hk]
  have hyx : y ≤ x := sub_le_self _ (mul_nonneg hxp.le (sub_nonneg.mpr hl.le))
  have hy' : y ∈ band := ⟨hl.le.trans hy.le,hyx.trans hx.2⟩
  have h₀ := h.support x hy'
  rw [hu y hy' hyx] at h₀
  have h₁ : (y-1)*(x-y) ≤ advance L x*(y-L y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (h.pos hy').le)
    rw [mul_right_comm (value L y),h.identity hy']
  have h₂ : advance L x*(t-L t) = (t-1)*(x-t) := by
    rw [he,mul_right_comm (value L t),h.identity ht]
  have h₃ : advance L x < (t-1)*(x-1) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right (h.vhi ht) (sub_nonneg.mpr hr.le)).trans_lt
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) (sub_pos.mpr hl))
  have h₄ := mul_lt_mul_of_pos_right h₃ (sub_pos.mpr hy)
  have h₅ := mul_le_mul_of_nonneg_left (h.step ht hy' hy.le).1 (h.next_nonneg x)
  unfold y at h₁ h₄ h₅
  linarith only [h₁,h₂,h₄,h₅]

theorem Root.max_limit (g : Root b) (hx : 1 < x) (hxb : x ≤ b) :
    ∃ t, Contact envelope x t :=
  envelope_slope.balanced envelope_chord ⟨hx.le,hxb.trans g.loc.2⟩ hx
    (fun _ hy hyx => min_eq_right (g.raw hy (hyx.trans hxb)))

theorem Root.max_stage (g : Root b) (n : ℕ) (hx : 1 < x) (hxb : x ≤ b) :
    ∃ t, Contact (stages n) x t :=
  (stage_slope n).balanced (finite_chord n) ⟨hx.le,hxb.trans g.loc.2⟩ hx
    (fun _ hy hyx => g.iterate n hy (hyx.trans hxb))

theorem Root.at_both (g : Root b) (n : ℕ) (ht : t ∈ band) (hb : t ≤ b)
    (hx : x ∈ band) :
    value envelope t*(x-t) ≤ envelope x ∧
      value (stages n) t*(x-t) ≤ stages (n+1) x := by
  have hg := envelope_line ht hx
  have hn := (stage_slope n).support x ht
  rw [cut,min_eq_right (g.raw ht hb)] at hg
  rw [g.iterate n ht hb] at hn
  exact ⟨hg,hn⟩

end
end DegreeGap.Pair

namespace DegreeGap.Pair
noncomputable section

variable {n : ℕ} {x t b : ℝ} {L : Curve}

def deficit (n : ℕ) (x : ℝ) := envelope x-stages n x

theorem deficit_nonneg (n : ℕ) (hx : x ∈ band) : 0 ≤ deficit n x :=
  sub_nonneg.mpr (below_envelope n hx)

theorem value_gap (n : ℕ) (ht : t ∈ band) :
    ratioCoord t*deficit n t ≤ (value envelope t-value (stages n) t)*t ∧
    value envelope t-value (stages n) t ≤ (t-1)*deficit n t := by
  have hp := sub_nonneg.mpr ((stage_slope n).compare envelope_slope
    (fun _ hy => below_envelope n hy) ht)
  have hi : (value envelope t-value (stages n) t)*(t-stages n t) =
      value envelope t*deficit n t := by
    unfold deficit;linarith only [envelope_slope.identity ht,(stage_slope n).identity ht]
  constructor
  · have h := mul_le_mul_of_nonneg_right (envelope_slope.price_bound ht) (deficit_nonneg n ht)
    linarith only [h,hi,mul_nonneg hp ((stage_slope n).range ht).1]
  · have h := mul_le_mul_of_nonneg_right (envelope_slope.vhi ht) (deficit_nonneg n ht)
    linarith only [h,hi,mul_le_mul_of_nonneg_left ((stage_slope n).room ht) hp]

theorem Contact.upper_gap (h : Contact L x t) (n : ℕ) :
    (value envelope t-value (stages n) t)*(x-t) ≤ ((x-1)/2)^2 * deficit n t := by
  have ht : (t-1)*(x-t) ≤ ((x-1)/2)^2 := by linarith only [sq_nonneg (x+1-2*t)]
  exact (mul_le_mul_of_nonneg_right (value_gap n h.loc).2
    (sub_nonneg.mpr h.less.le)).trans (by
      linarith only [mul_le_mul_of_nonneg_right ht (deficit_nonneg n h.loc)])

theorem Contact.lower_gap (h : Contact L x t) (n : ℕ) :
    (ratioCoord x/2)^2 * deficit n t ≤ (value envelope t-value (stages n) t)*(x-t) := by
  have hp := sub_nonneg.mpr ((stage_slope n).compare envelope_slope
    (fun _ hy => below_envelope n hy) h.loc)
  have hc : ratioCoord t*t = t-1 := div_mul_cancel₀ _ (zero_lt_one.trans h.inner).ne'
  have hs := pow_le_pow_left₀ (div_nonneg (coord_nonneg (h.inner.le.trans h.less.le)) (by norm_num : (0:ℝ) ≤ 2)) h.tall 2
  apply le_trans (mul_le_mul_of_nonneg_right hs (deficit_nonneg n h.loc))
  have ht := mul_le_mul_of_nonneg_left (value_gap n h.loc).1 (coord_nonneg h.inner.le)
  have hd := congrArg (fun v => v*(value envelope t-value (stages n) t)) hc
  linarith only [ht,hd,mul_le_mul_of_nonneg_left h.short hp]

theorem Root.deficit_top (g : Root b) (n : ℕ) (hx : 1 < x) (hxb : x ≤ b) :
    ∃ t, Contact envelope x t ∧ deficit (n+1) x ≤ ((x-1)/2)^2 * deficit n t := by
  obtain ⟨t,h⟩ := g.max_limit hx hxb
  have ht := (g.at_both n h.loc (h.less.le.trans hxb) ⟨hx.le,hxb.trans g.loc.2⟩).2
  have he := h.high
  rw [envelope_fixed (show x ∈ band from ⟨hx.le,hxb.trans g.loc.2⟩)] at he
  refine ⟨t,h,le_trans ?_ (h.upper_gap n)⟩
  rw [deficit,he,sub_mul]
  exact sub_le_sub_left ht _

theorem Root.deficit_bot (g : Root b) (n : ℕ) (hx : 1 < x) (hxb : x ≤ b) :
    ∃ t, Contact (stages n) x t ∧ (ratioCoord x/2)^2 * deficit n t ≤ deficit (n+1) x := by
  obtain ⟨t,h⟩ := g.max_stage n hx hxb
  have ht := (g.at_both n h.loc (h.less.le.trans hxb) ⟨hx.le,hxb.trans g.loc.2⟩).1
  refine ⟨t,h,(h.lower_gap n).trans ?_⟩
  rw [deficit,stages,h.high,sub_mul]
  exact sub_le_sub_right ht _

theorem Root.initial_top (g : Root b) (hx : 1 < x) (hxb : x ≤ b) :
    deficit 0 x ≤ ((x-1)/2)^2 := by
  obtain ⟨t,h⟩ := g.max_limit hx hxb
  have he := h.high
  rw [envelope_fixed (show x ∈ band from ⟨hx.le,hxb.trans g.loc.2⟩)] at he
  simp only [deficit,stages,sub_zero,he]
  linarith only [mul_le_mul_of_nonneg_right (envelope_slope.vhi h.loc)
    (sub_nonneg.mpr h.less.le),sq_nonneg (x+1-2*t)]

theorem Root.initial_bot (g : Root b) (hx : 1 < x) (hxb : x ≤ b) :
    (ratioCoord x/2)^2 ≤ deficit 0 x := by
  let t := (x+1)/2
  have ht : t ∈ band := by unfold t;constructor <;> linarith only [hx,hxb,g.hi]
  have ht' : t ≤ x := by unfold t;linarith only [hx]
  have hh : ratioCoord x/2 ≤ value envelope t := by
    apply le_trans _ (envelope_slope.price_bound ht)
    unfold ratioCoord
    rw [div_div,div_le_div_iff₀ (mul_pos (zero_lt_one.trans hx) (by norm_num))
      (zero_lt_one.trans_le ht.1)]
    unfold t
    linarith only [sq_nonneg (x-1)]
  have hl : ratioCoord x/2 ≤ x-t := by unfold t;linarith only [coord_le hx.le]
  have hz := div_nonneg (coord_nonneg hx.le) (by norm_num : (0:ℝ) ≤ 2)
  simp only [deficit,stages,sub_zero,pow_two]
  exact (mul_le_mul hh hl hz (envelope_slope.vlo ht)).trans
    (g.at_both 0 ht (ht'.trans hxb) ⟨hx.le,hxb.trans g.loc.2⟩).1

end
end DegreeGap.Pair

namespace DegreeGap.Pair
noncomputable section

/-- At horizon n+2 the two bounds have the same quadratic exponent. -/
def precision (n : ℕ) (d : ℝ) : ℝ := d^(2*(n+1))/2^((n+1)*(n+2))

theorem precision_zero (d : ℝ) : precision 0 d = (d/2)^2 := by
  unfold precision
  rw [div_pow]

theorem precision_next (n : ℕ) (d : ℝ) :
    precision (n+1) d = (d/2)^2*precision n (d/2) := by
  unfold precision
  rw [← mul_div_assoc,← pow_add,div_pow,div_div,← pow_add]
  rw [show 2+2*(n+1)=2*(n+1+1) by ring,
    show 2*(n+1+1)+(n+1)*(n+2)=(n+1+1)*(n+1+2) by ring]

theorem precision_mono (n : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e) :
    precision n d ≤ precision n e :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hd he _) (by positivity)

variable {n : ℕ} {x b c : ℝ}

theorem Root.deficit_bounds (g : Root b) (n : ℕ) (hx : 1 < x) (hxb : x ≤ b) :
    precision n (ratioCoord x) ≤ deficit n x ∧ deficit n x ≤ precision n (x-1) := by
  induction n generalizing x with
  | zero =>
    rw [precision_zero,precision_zero]
    exact ⟨g.initial_bot hx hxb,g.initial_top hx hxb⟩
  | succ n ih =>
    rw [precision_next,precision_next]
    constructor
    · obtain ⟨t,h,he⟩ := g.deficit_bot n hx hxb
      have hg := ih h.inner (h.less.le.trans hxb)
      exact (mul_le_mul_of_nonneg_left
        ((precision_mono n (div_nonneg (coord_nonneg hx.le) (by norm_num : (0:ℝ) ≤ 2)) h.tall).trans hg.1)
        (sq_nonneg _)).trans he
    · obtain ⟨t,h,he⟩ := g.deficit_top n hx hxb
      have hg := ih h.inner (h.less.le.trans hxb)
      have ht : t-1 ≤ (x-1)/2 := by linarith only [h.short]
      exact he.trans (mul_le_mul_of_nonneg_left
        (hg.2.trans (precision_mono n (sub_nonneg.mpr h.inner.le) ht)) (sq_nonneg _))

theorem FiniteRoot.after_limit (f : FiniteRoot n c) (g : Root b) : b ≤ c := by
  by_contra! hh
  have he := ((stage_slope n).step f.loc g.loc hh.le).1
  linarith only [he,f.level,g.level,below_envelope n g.loc,hh]

theorem FiniteRoot.comparison (f : FiniteRoot n c) (g : Root b) :
    deficit n b / 12 ≤ rate c-rate b ∧ rate c-rate b ≤ 9/50 * deficit n b := by
  have hbc := f.after_limit g
  have he := (stage_slope n).step g.loc f.loc hbc
  have hd : c-b ≤ deficit n b ∧ 2*deficit n b ≤ 3*(c-b) := by
    unfold deficit
    constructor <;> linarith only [he.1,he.2,f.level,g.level]
  have hp : 0 < 2*b*c := by
    have hb := zero_lt_one.trans_le g.loc.1
    have hc := zero_lt_one.trans_le f.loc.1
    positivity
  have hi : (rate c-rate b)*(2*b*c) = c-b := by
    have h₁ : 0 < b := by linarith only [g.low]
    have h₂ : 0 < c := by linarith only [f.low]
    unfold rate
    field_simp
    ring
  have hn := deficit_nonneg n g.loc
  have h₁ : 2*b*c ≤ 8 := by
    linarith only [mul_le_mul g.hi f.window.hi (zero_le_one.trans f.loc.1) (by norm_num)]
  have h₂ : 50/9 ≤ 2*b*c := by
    linarith only [mul_le_mul g.low f.low (by norm_num) (zero_le_one.trans g.loc.1)]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hi,hd.2,mul_le_mul_of_nonneg_left h₁ hn]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hi,hd.1,mul_le_mul_of_nonneg_left h₂ hn]

theorem FiniteRoot.gap (f : FiniteRoot n c) (g : Root b) :
    precision n ((b-1)/b) / 12 ≤ rate c-rate b ∧
      rate c-rate b ≤ 9/50 * precision n (b-1) := by
  obtain ⟨hs,hu⟩ := g.deficit_bounds n (show 1 < b by linarith only [g.low]) le_rfl
  exact ⟨(div_le_div_of_nonneg_right hs (by norm_num)).trans (f.comparison g).1,
    (f.comparison g).2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

theorem FiniteRoot.strict (f : FiniteRoot n c) (g : Root b) : rate b < rate c := by
  have hb : 1 < b := by linarith only [g.low]
  have hp : 0 < precision n ((b-1)/b) / 12 := by
    have ha : 0 < b-1 := sub_pos.mpr hb
    have hb' := zero_lt_one.trans hb
    unfold precision;positivity
  exact sub_pos.mp (hp.trans_le (f.gap g).1)

end
end DegreeGap.Pair
