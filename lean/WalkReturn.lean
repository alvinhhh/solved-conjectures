import WalkGap

/-! A return without immediate reversals forces an excess in the mean
hitting time. Count only the intermediate branch vertices, with repetition. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α}
variable {s x y z w : α} {h m : ℕ} {f : α → ℝ} {M : ℝ}

inductive Passage (G : Graph α) (s : α) : ℕ → α → α → Prop where
  | start {y : α} (hy : y ∈ G.N s) : Passage G s 0 s y
  | inner {h : ℕ} {x y z : α} (e : Passage G s h x y) (hz : z ∈ G.N y)
      (hne : x ≠ z) (hd : G.D y = 2) : Passage G s h y z
  | branch {h : ℕ} {x y z : α} (e : Passage G s h x y) (hz : z ∈ G.N y)
      (hne : x ≠ z) (hd : 3 ≤ G.D y) : Passage G s (h+1) y z

omit [DecidableEq α] in
lemma Passage.last (e : G.Passage s h x y) : y ∈ G.N x := by
  cases e with
  | start h => exact h
  | inner _ h _ _ => exact h
  | branch _ h _ _ => exact h

lemma Passage.transmit (e : G.Passage s h x y) (r : G.RegularRuns)
    (p : G.Potential m f) (hb : ∀ v ∈ G.V, f v ≤ f s) :
    f s / (6:ℝ)^h ≤ G.adjusted m f x y := by
  induction e with
  | start hy =>
    rw [pow_zero,div_one]
    exact r.source_adjusted hy (hb _ (G.sub _ hy)) m
  | inner e hz hne hd ih =>
    exact ih.trans (r.advance_two p hz (G.flip e.last) hne hd)
  | branch e hz hne hd ih =>
    rw [pow_succ,← div_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
    rw [mul_comm]
    exact ih.trans (r.advance_branch p hz (G.flip e.last) hne hd)

private lemma RegularRuns.return_value (r : G.RegularRuns) (p : G.Potential m f)
    (hx : x ∈ G.N s) (hd : G.D s = 2) (e : G.Passage s h x s)
    (hb : ∀ v ∈ G.V, f v ≤ f s) :
    5/13 * (f s/(6:ℝ)^h - 58) ≤
      ∑ w ∈ G.N s, G.rq w s * G.gap m f w s := by
  have hh := r.lengths x s (G.flip hx)
  unfold runLength at hh
  have h2 : (G.depth x s:ℝ) ≤ 2 := by exact_mod_cast (show G.depth x s ≤ 2 by omega)
  have ht := e.transmit r p hb
  unfold adjusted at ht
  have bound : f s/(6:ℝ)^h - 58 ≤ G.gap m f x s := by linarith only [h2,ht]
  have hlow : ∀ w ∈ G.N s, 0 ≤ G.rq w s * G.gap m f w s :=
    fun _ hw => mul_nonneg (r.rq_pos (G.flip hw)).le (r.gap_nonneg p (G.flip hw))
  refine le_trans ?_ (single_le_sum hlow hx)
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 5/13)).trans
    (mul_le_mul_of_nonneg_right ((r.internal_incoming hd).2 _ hx)
      (r.gap_nonneg p (G.flip hx)))

/-- Every such return at an internal target gives a quantitative lower bound. -/
theorem Passage.penalty (e : G.Passage s h x s) (r : G.RegularRuns) (hd : G.D s = 2)
    (hc : G.Connected) (hm : G.mass G.V = 2*m) (hp : G.Peak M)
    (hb : M ≤ 2*(m:ℝ)+1) :
    5/13 * (M/(6:ℝ)^h - 58) ≤ 105/104*(M+loss m) - (2*(m:ℝ)-2) := by
  have hs := G.sub x e.last
  let f : α → ℝ := fun v => M - G.mean v s
  have ht := mean_hits hc s hs
  have h0 : f s = M := by simp [f,ht.1]
  have hf : G.Potential m f := hp.potential hc hb hs
  have hmax : ∀ v ∈ G.V, f v ≤ f s := by
    intro v hv
    rw [h0]
    exact sub_le_self _ (hc.mean_nonneg hv hs)
  have hw := r.return_value hf (G.flip e.last) hd e hmax
  rw [r.gap_sum m f s _ (Subset.refl _),h0] at hw
  have hsum := G.target_sum hs ht
  have he : (∑ w ∈ G.N s, G.rq w s) = 105/104 := (r.internal_incoming hd).1
  rw [he] at hw
  have hv : (G.N s).card = 2 := hd
  unfold f at hw
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hv,Nat.cast_ofNat] at hw
  rw [hm,hd,Nat.cast_mul,Nat.cast_ofNat] at hsum
  linarith only [hw,hsum]

theorem Passage.no_short (e : G.Passage s h x s) (r : G.RegularRuns) (hd : G.D s = 2)
    (hc : G.Connected) (hm : G.mass G.V = 2*m) (hl : 12000000 ≤ m)
    (hp : G.Peak M) (hb : M ≤ 2*(m:ℝ)+1) : 3 ≤ h := by
  have he := e.penalty r hd hc hm hp hb
  have hcost : loss m + 58 ≤ (m:ℝ)/2000 := binary_cost hl
  have hlarge : (12000000:ℝ) ≤ m := by exact_mod_cast hl
  by_contra hn
  rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl|rfl|rfl <;>
    norm_num at he <;> linarith only [he,hb,hcost,hlarge]

end WalkExtrema.Graph
