import WalkRegular

/-! A normalized error propagates without multiplicative loss through
each degree-two vertex and with factor 1/6 at each branch. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y z : α} {m : ℕ}
variable {f : α → ℝ} {M : ℝ}

structure Potential (G : Graph α) (m : ℕ) (f : α → ℝ) : Prop where
  low : ∀ i ∈ G.V, 0 ≤ f i
  high : ∀ i ∈ G.V, f i ≤ 2*(m:ℝ)+1
  step : ∀ i ∈ G.V, ∑ w ∈ G.N i, f w ≤ (G.D i:ℝ)*(1+f i)

lemma Peak.potential (hp : G.Peak M) (hc : G.Connected) (hm : M ≤ 2*(m:ℝ)+1)
    (hy : y ∈ G.V) : G.Potential m (fun x => M - G.mean x y) := by
  refine ⟨fun _ hx => sub_nonneg.mpr (hp.1 _ hx y hy),
    fun _ hx => (sub_le_self M (hc.mean_nonneg hx hy)).trans hm,?_⟩
  intro x hx
  have e := mean_hits hc y hy
  by_cases h : x = y
  · subst x
    have ht := G.target_sum hy e
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (G.D y:ℝ) * M - _ ≤ _
    have h0 : G.mean y y = 0 := e.1
    rw [h0]
    linarith only [ht,Nat.cast_nonneg (α := ℝ) (G.mass G.V)]
  · exact (complement_sum e hx h).le

def gap (G : Graph α) (m : ℕ) (f : α → ℝ) (x y : α) : ℝ :=
  (f x - f y) / G.rq x y + (f y + loss m)

def adjusted (G : Graph α) (m : ℕ) (f : α → ℝ) (x y : α) : ℝ :=
  G.gap m f x y + (26 + 16*(G.depth x y:ℝ))

lemma RegularRuns.rq_pos (r : G.RegularRuns) (hy : y ∈ G.N x) :
    0 < G.rq x y :=
  lt_of_lt_of_le (by norm_num) (r.regular_fixed.low hy)

lemma RegularRuns.rq_gap (r : G.RegularRuns) (hy : y ∈ G.N x) (m : ℕ) (f : α → ℝ) :
    G.rq x y * G.gap m f x y = f x - f y + G.rq x y*(f y+loss m) := by
  rw [gap,mul_add,mul_div_cancel₀ _ (r.rq_pos hy).ne']

lemma RegularRuns.rest_gap (r : G.RegularRuns) (hy : y ∈ G.N x) (m : ℕ) (f : α → ℝ) :
    G.rest G.rq x y * G.gap m f x y =
      f x - f y + G.rest G.rq x y*(f x+loss m) := by
  have h := r.regular_fixed.balance r.short hy
  calc
    _ = (1+G.rest G.rq x y) * (G.rq x y * G.gap m f x y) := by
      rw [← mul_assoc,mul_comm _ (G.rq x y),h]
    _ = _ := by
      rw [r.rq_gap hy]
      linarith only [congrArg (fun u : ℝ => u*(f y+loss m)) h]

lemma RegularRuns.gap_nonneg (r : G.RegularRuns) (p : G.Potential m f) (hy : y ∈ G.N x) :
    0 ≤ G.gap m f x y := by
  have ht := r.regular_fixed.transfer r.short f p.low p.step (steps m) x y hy
  have he := mul_le_mul_of_nonneg_left (binary_transfer (p.high y (G.sub x hy))) (r.rq_pos hy).le
  apply nonneg_of_mul_nonneg_right _ (r.rq_pos hy)
  rw [r.rq_gap hy]
  linarith only [ht,he]

lemma RegularRuns.gap_sum (r : G.RegularRuns) (m : ℕ) (f : α → ℝ) (x : α)
    (S : Finset α) (hs : S ⊆ G.N x) :
    ∑ w ∈ S, G.rq w x * G.gap m f w x =
    (∑ w ∈ S, f w) - (S.card:ℝ)*f x + (∑ w ∈ S, G.rq w x)*(f x+loss m) := by
  calc
    _ = ∑ w ∈ S, (f w - f x + G.rq w x*(f x+loss m)) :=
      sum_congr rfl fun _ hw => r.rq_gap (G.flip (hs hw)) m f
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]

lemma RegularRuns.local_gap (r : G.RegularRuns) (p : G.Potential m f)
    (hy : y ∈ G.N x) (hz : z ∈ G.N x) (hne : z ≠ y) :
    G.rq z x * G.gap m f z x ≤ G.rest G.rq x y * G.gap m f x y + G.D x := by
  have h := p.step x (G.mem_of_adj hy)
  rw [← add_sum_erase _ _ hy] at h
  have he : (((G.N x).erase y).card:ℝ)+1 = G.D x := by
    exact_mod_cast (card_erase_add_one hy)
  have lo : ∀ w ∈ (G.N x).erase y, 0 ≤ G.rq w x * G.gap m f w x := by
    intro w hw
    have hw' := G.flip (mem_erase.mp hw).2
    exact mul_nonneg (r.rq_pos hw').le (r.gap_nonneg p hw')
  refine (single_le_sum lo (mem_erase.mpr ⟨hne,hz⟩)).trans ?_
  rw [r.gap_sum m f x _ (erase_subset _ _),r.rest_gap hy]
  unfold rest
  linarith only [h,congrArg (fun u : ℝ => u*f x) he]

lemma RegularRuns.advance_two (r : G.RegularRuns) (p : G.Potential m f)
    (hy : y ∈ G.N x) (hz : z ∈ G.N x) (hne : z ≠ y) (hd : G.D x = 2) :
    G.adjusted m f z x ≤ G.adjusted m f x y := by
  have hp : G.N x = {y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset hy (singleton_subset_iff.mpr hz))
    rw [card_eq_two.mpr ⟨y,z,hne.symm,rfl⟩]
    exact hd.le
  have h := r.local_gap p hy hz hne
  rw [rest_pair hne.symm hp,hd,Nat.cast_ofNat] at h
  unfold adjusted
  rw [r.short.depth_step hne.symm hp,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_left _ (r.rq_pos (G.flip hz))
  linarith only [h,r.regular_fixed.low (G.flip hz)]

lemma RegularRuns.advance_branch (r : G.RegularRuns) (p : G.Potential m f)
    (hy : y ∈ G.N x) (hz : z ∈ G.N x) (hne : z ≠ y) (hd : 3 ≤ G.D x) :
    G.adjusted m f z x ≤ 6 * G.adjusted m f x y := by
  have h := r.local_gap p hy hz hne
  have h7 := r.degrees x (G.mem_of_adj hy) hd
  rw [r.branch_rest hd hy,rq,r.branch_in hd hz,h7] at h
  unfold adjusted
  rw [r.branch_in hd hz,depth_branch hd]
  push_cast at h ⊢
  linarith only [h]

lemma RegularRuns.source_adjusted (r : G.RegularRuns) (hy : y ∈ G.N x)
    (hxy : f y ≤ f x) (m : ℕ) : f x ≤ G.adjusted m f x y := by
  have hl : 0 ≤ loss m := by unfold loss; positivity
  have hi : f x - f y ≤ (f x - f y) / G.rq x y :=
    (le_div_iff₀ (r.rq_pos hy)).mpr
      (mul_le_of_le_one_right (sub_nonneg.mpr hxy) (r.regular_fixed.high hy))
  unfold adjusted gap
  linarith only [hi,hl,Nat.cast_nonneg (α := ℝ) (G.depth x y)]

end WalkExtrema.Graph
