import PowerBasic
import PowerSlide

namespace RationalPower

def indices (p e : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (min p (e+1))).sigma (fun i => Finset.range (e+1-i))

def sample (w : Bits) (s p : ℕ) (a : Σ _ : ℕ, ℕ) :=
  block w (s+a.1) (2*p+a.2)

def J (p e : ℕ) := (indices p e).card

private theorem count_rows (e r : ℕ) (hr : r ≤ e+1) :
    2 * (∑ i ∈ Finset.range r, (e+1-i)) + r*r = r*(2*e+3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    specialize ih (by omega)
    rw [Finset.sum_range_succ, Nat.succ_mul r (r+1), Nat.mul_succ r r,
      Nat.succ_mul r (2*e+3)]
    omega

theorem count_indices (p e : ℕ) :
    let r := min p (e+1)
    2 * J p e + r*r = r*(2*e+3) := by
  simp only [J, indices, Finset.card_sigma, Finset.card_range]
  exact count_rows e _ (min_le_right _ _)

private theorem index_bounds {p e : ℕ} {a : Σ _ : ℕ, ℕ} (ha : a ∈ indices p e) :
    a.1 < p ∧ a.1 + a.2 ≤ e := by
  simp only [indices, Finset.mem_sigma, Finset.mem_range] at ha
  omega

/-- At every sampled phase, the first p letters differ from any shift by 1 to p−1. -/
private theorem distinct_shift {w : Bits} {n s p e : ℕ} (h : Patch w n s p e)
    {i d : ℕ} (hi : i ≤ e) (hd : 0 < d) (hdp : d < p) :
    ¬ EqualShift w (s+i) d p := by
  intro hs
  have hp : EqualShift w (s+i) p d := by
    intro t ht
    rw [Nat.add_assoc s i t]
    exact h.shift (i+t) (by omega)
  have hc : Nat.Coprime p (ones w (s+i) p) := by
    rw [slide h.shift i (by omega)]
    exact h.cop
  exact no_short_shift hp hs hc hd hdp

private theorem sample_admits {w : Bits} {n s p e : ℕ} (h : Patch w n s p e)
    {a : Σ _ : ℕ, ℕ} (ha : a ∈ indices p e) :
    sample w s p a ∈ factors w n ∧ Admits (sample w s p a) p ∧
    ∀ d < p, ¬ Admits (sample w s p a) d := by
  have hb := (index_bounds ha).2
  unfold sample
  refine ⟨?_, ⟨h.pos, ?_, ?_⟩, ?_⟩
  · rw [mem_factors, block_length]
    have := h.fits
    exact ⟨s+a.1, by omega, rfl⟩
  · rw [block_length]
    omega
  · rw [period_block]
    intro t ht
    rw [Nat.add_assoc s a.1 t]
    exact h.shift (a.1+t) (by omega)
  · rintro d hdp ⟨hd, _, hs⟩
    rw [period_block] at hs
    apply distinct_shift h (i := a.1) (by omega) hd hdp
    intro t ht
    exact hs t (by omega)

private theorem distinct_phase {w : Bits} {n s p e : ℕ} (h : Patch w n s p e)
    {i j t : ℕ} (hi : i ≤ e) (hj : j < p) (hij : i < j)
    (he : block w (s+i) (2*p+t) = block w (s+j) (2*p+t)) : False := by
  apply distinct_shift h (i := i) (d := j-i) hi (by omega) (by omega)
  intro k hk
  rw [show s+i+k+(j-i) = s+j+k by omega]
  exact (block_agree _ _ _ _ _).mp he k (by omega)

private theorem sample_inj {w : Bits} {n s p e : ℕ} (h : Patch w n s p e) :
    Set.InjOn (sample w s p) (indices p e) := by
  rintro ⟨i,t⟩ hi ⟨j,u⟩ hj he
  have bi : i < p ∧ i+t ≤ e := index_bounds hi
  have bj : j < p ∧ j+u ≤ e := index_bounds hj
  change block w (s+i) (2*p+t) = block w (s+j) (2*p+u) at he
  have hlen := congrArg List.length he
  rw [block_length, block_length] at hlen
  have htu : t = u := by omega
  subst u
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (distinct_phase h (by omega) bj.1 hij he).elim
  · rw [hij]
  · exact (distinct_phase h (by omega) bi.1 hij he.symm).elim

theorem gain {w : Bits} {n s p e : ℕ} (h : Patch w n s p e)
    {b : ℕ} (hb : p < b) :
    (below w n p).card + J p e ≤ (below w n b).card := by
  let S := (indices p e).image (sample w s p)
  have hcard : S.card = J p e := Finset.card_image_of_injOn (sample_inj h)
  have hdis : Disjoint (below w n p) S := by
    apply Finset.disjoint_left.mpr
    intro v hv hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_, d, hd, had⟩ := (mem_below _ _ _ _).mp hv
    exact (sample_admits h ha).2.2 d hd had
  rw [← hcard, ← Finset.card_union_of_disjoint hdis]
  apply Finset.card_le_card
  intro v hv
  rw [mem_below]
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨hf, d, hd, had⟩ := (mem_below _ _ _ _).mp hv
    exact ⟨hf, d, Nat.lt_trans hd hb, had⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hf, had, _⟩ := sample_admits h ha
    exact ⟨hf, p, hb, had⟩

end RationalPower
