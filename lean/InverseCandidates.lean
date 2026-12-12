import InverseTree
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! A list of at most ten candidates, including all ties. -/

section
namespace InverseIndex

private theorem gain_eq (k : ℕ) : gain k = slope k * (k : ℚ) := by
  unfold gain slope
  field_simp
  ring

private theorem gain_le {r c : ℕ} (hr : r ≤ c) : gain r ≤ slope c * (r : ℚ) := by
  rw [gain_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold slope
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  have : (r : ℚ) ≤ c := by exact_mod_cast hr
  linarith

private theorem slope_lb (c : ℕ) : 3/4 ≤ slope c := by
  unfold slope
  have h : 1 / (2 * ((c : ℚ)+2)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℚ) c])
  linarith

theorem curvature_gt {c : ℕ} (hc : 2 ≤ c) : 1/8 < curvature c := by
  unfold curvature
  have hp : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hs := slope_lb c
  have h : 0 < slope c * (1 / (4*(c : ℚ))) :=
    mul_pos (by linarith) (by positivity)
  linarith

private theorem slots_even (i : ℕ) :
    stagger (2*i) = i^2+i ∧ nextSlot (2*i) = i+1 := by
  unfold stagger nextSlot
  rw [show (2*i+1)^2 = 4*(i^2+i)+1 by ring]
  omega

private theorem slots_odd (i : ℕ) :
    stagger (2*i+1) = (i+1)^2 ∧ nextSlot (2*i+1) = i+1 := by
  unfold stagger nextSlot
  rw [show (2*i+1+1)^2 = 4*(i+1)^2 by ring]
  omega

private theorem slot_bound {c q r K : ℕ} (hc : 2 ≤ c) (hr : r ≤ c) (hk : q*c+r = K) :
    (K : ℚ)^2 / (4*c) + (K : ℚ)/2 ≤
      (c : ℚ) * (stagger q : ℚ) + (r : ℚ) * (nextSlot q : ℚ) := by
  subst K
  have hp : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hrc : (r : ℚ) ≤ c := by exact_mod_cast hr
  rcases Nat.even_or_odd q with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, ← two_mul, (slots_even i).1, (slots_even i).2]
    push_cast
    field_simp
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) r)
      (show 0 ≤ 2*(c : ℚ)-r by linarith)]
  · rw [hi, (slots_odd i).1, (slots_odd i).2]
    push_cast
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hrc)
      (show 0 ≤ (c : ℚ)+r by positivity)]

private theorem diameter_bound {N c K : ℕ} (hc : 2 ≤ c) (hf : feasible N c K) :
    K ≤ N ∧ nextSlot (K/c) ≤ N-K := by
  obtain ⟨hmin, hmax⟩ := hf
  unfold cap at hmax
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < c+1)).mp hmax
  have hq : K/c + K ≤ N-1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c)
    rw [Nat.mul_add, Nat.mul_comm c (K/c), Nat.mul_comm c K]
    rw [Nat.mul_add, Nat.mul_one] at h
    have := Nat.div_mul_le_self K c
    omega
  unfold nextSlot
  generalize K/c = q at hq ⊢
  omega

private theorem envelope_eq {N c K : ℕ} (hK : K ≤ N) :
    envelope N c K =
      3 * ((N-K : ℕ) : ℚ)^2 / 8 + 3 * ((N-K : ℕ) : ℚ) / 2 + (K : ℚ) +
      slope c * ((K : ℚ) * ((N-K : ℕ) : ℚ) - ((K : ℚ)^2 / (4*c) + (K : ℚ)/2)) := by
  unfold envelope linear curvature
  rw [Nat.cast_sub hK]
  ring

private theorem score_eq {N c K q r : ℕ} (hq : K/c = q) (hr : K%c = r) :
    score N c K = pathScore (N-K) + (K : ℚ) +
      slope c * (c : ℚ) * ((q : ℚ) * ((N-K : ℕ) : ℚ) - (stagger q : ℚ)) +
      gain r * (((N-K : ℕ) : ℚ) - (nextSlot q : ℚ)) := by
  have hk : q*c+r = K := by rw [← hq, ← hr, Nat.mul_comm, Nat.div_add_mod]
  unfold score blockScore
  simp only [hq, hr, hk, gain_eq c]

theorem envelope_upper {N c K : ℕ} (hc : 2 ≤ c) (hf : feasible N c K) :
    score N c K ≤ envelope N c K + 1/8 := by
  let q := K/c
  let r := K%c
  have hr : r ≤ c := (Nat.mod_lt K (by omega : 0 < c)).le
  have hk : q*c+r = K := by rw [Nat.mul_comm, Nat.div_add_mod]
  obtain ⟨hKN, hslot⟩ := diameter_bound hc hf
  have hD : (nextSlot q : ℚ) ≤ ((N-K : ℕ) : ℚ) := by exact_mod_cast hslot
  have hgain := mul_le_mul_of_nonneg_right (gain_le hr) (sub_nonneg.mpr hD)
  have hb := mul_le_mul_of_nonneg_left (slot_bound hc hr hk)
    (show 0 ≤ slope c by linarith [slope_lb c])
  have hk' : (q : ℚ)*c+r = (K : ℚ) := by exact_mod_cast hk
  have hfull := congrArg (fun k : ℚ => slope c * k * ((N-K : ℕ) : ℚ)) hk'
  have hpar : (((N-K)%2 : ℕ) : ℚ) ≤ 1 := by
    exact_mod_cast (show (N-K)%2 ≤ 1 by omega)
  rw [score_eq (q := q) (r := r) rfl rfl, envelope_eq hKN]
  unfold pathScore
  linarith only [hgain, hb, hfull, hpar]

theorem envelope_lower {N c K : ℕ} (hc : 2 ≤ c) (hf : feasible N c K)
    (hm : 2*c ∣ K) : envelope N c K ≤ score N c K := by
  obtain ⟨i, hi⟩ := hm
  have hk : K = 2*i*c := by rw [hi]; ring
  have hq : K/c = 2*i := by rw [hk, Nat.mul_div_cancel _ (by omega)]
  have hr : K%c = 0 := by rw [hk, Nat.mul_mod_left]
  have hp : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have he : (K : ℚ)^2 / (4*c) + (K : ℚ)/2 = (c : ℚ) * (stagger (2*i) : ℚ) := by
    rw [hk, (slots_even i).1]
    push_cast
    field_simp
    ring
  have hk' : (K : ℚ) = 2*(i : ℚ)*c := by exact_mod_cast hk
  rw [score_eq hq hr, envelope_eq (diameter_bound hc hf).1, he,
    show gain 0 = 0 by norm_num [gain]]
  unfold pathScore
  rw [hk']
  push_cast
  linarith only [Nat.cast_nonneg (α := ℚ) ((N-K)%2)]

end InverseIndex
end

section
/-! The concave envelope localizes every optimum to two adjacent blocks. -/
namespace InverseIndex

/-- Index of the last even block boundary before the vertex of the
quadratic, clipped at the last feasible even boundary. -/
def anchor (N c : ℕ) : ℕ :=
  min (cap N c / (2*c)) ⌊linear N c / (4 * (c : ℚ) * curvature c)⌋₊

private theorem beats_left {N c K J : ℕ} (hc : 2 ≤ c) (hk : feasible N c K)
    (hj : feasible N c J) (hm : 2*c ∣ J) (hlt : K < J)
    (hs : 2 * (J : ℚ) * curvature c ≤ linear N c) : score N c K < score N c J := by
  have h1 : (1 : ℚ) ≤ J - (K : ℚ) := by
    have : (K : ℚ) + 1 ≤ J := by exact_mod_cast hlt
    linarith
  have h2 := mul_le_mul_of_nonneg_left hs (show (0 : ℚ) ≤ J - (K : ℚ) by linarith)
  have h3 : (1 : ℚ) ≤ ((J : ℚ) - K)^2 := by nlinarith
  have h4 := curvature_gt hc
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ curvature c by linarith)
  refine lt_of_le_of_lt (envelope_upper hc hk) (lt_of_lt_of_le ?_ (envelope_lower hc hj hm))
  unfold envelope
  linarith only [h2, h4, h5]

private theorem beats_right {N c K J : ℕ} (hc : 2 ≤ c) (hk : feasible N c K)
    (hj : feasible N c J) (hm : 2*c ∣ J) (hlt : J < K)
    (hs : linear N c ≤ 2 * (J : ℚ) * curvature c) : score N c K < score N c J := by
  have h1 : (1 : ℚ) ≤ K - (J : ℚ) := by
    have : (J : ℚ) + 1 ≤ K := by exact_mod_cast hlt
    linarith
  have h2 := mul_le_mul_of_nonneg_left hs (show (0 : ℚ) ≤ K - (J : ℚ) by linarith)
  have h3 : (1 : ℚ) ≤ ((K : ℚ) - J)^2 := by nlinarith
  have h4 := curvature_gt hc
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ curvature c by linarith)
  refine lt_of_le_of_lt (envelope_upper hc hk) (lt_of_lt_of_le ?_ (envelope_lower hc hj hm))
  unfold envelope
  linarith only [h2, h4, h5]

theorem best_window {N c K : ℕ} (hc : 2 ≤ c) (h : best N c K) :
    2 * anchor N c * c ≤ K ∧ K ≤ (2 * anchor N c + 2) * c := by
  let d : ℚ := 4 * (c : ℚ) * curvature c
  have hcv : 0 < curvature c := lt_trans (by norm_num) (curvature_gt hc)
  have hp : 0 < d := by unfold d; positivity
  let a := anchor N c
  have hcap : a ≤ cap N c / (2*c) := min_le_left _ _
  have hfl : a ≤ ⌊linear N c / d⌋₊ := min_le_right _ _
  have hbase := h.1.1
  have htop := h.1.2
  have h2c : 0 < 2*c := by omega
  constructor
  · by_contra! hlt
    change K < 2*a*c at hlt
    have hap : 0 < a := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0] at hlt
      simp at hlt
    have hs : 0 ≤ linear N c / d := by
      by_contra! hn
      have hh := Nat.floor_le_of_le (n := 0) (a := linear N c / d) (by simpa using hn.le)
      omega
    have hh : (a : ℚ) ≤ linear N c / d :=
      le_trans (by exact_mod_cast hfl) (Nat.floor_le hs)
    have hj : feasible N c (2*a*c) := by
      have := (Nat.le_div_iff_mul_le h2c).mp hcap
      exact ⟨by omega, by rwa [show 2*a*c = a*(2*c) by ring]⟩
    have ht := (le_div_iff₀ hp).mp hh
    have hm : 2*c ∣ 2*a*c := ⟨a, by ring⟩
    refine (not_lt_of_ge (h.2 _ hj)) (beats_left hc h.1 hj hm hlt ?_)
    push_cast
    unfold d at ht
    linarith only [ht]
  · by_contra! hlt
    change (2*a+2)*c < K at hlt
    have he : (2*a+2)*c = (a+1)*(2*c) := by ring
    have hltcap : a < cap N c / (2*c) :=
      (Nat.le_div_iff_mul_le h2c).mpr (by rw [← he]; omega)
    have hle : ⌊linear N c / d⌋₊ ≤ a := by
      have heq : a = min (cap N c / (2*c)) ⌊linear N c / d⌋₊ := rfl
      omega
    have hh : linear N c / d < ((a + 1 : ℕ) : ℚ) :=
      Nat.lt_of_floor_lt (Nat.lt_succ_of_le hle)
    have htop' := (div_lt_iff₀ hp).mp hh
    have hlower : c ≤ (2*a+2)*c := by
      rw [he, Nat.succ_mul]
      omega
    have hj : feasible N c ((2*a+2)*c) := ⟨hlower, by omega⟩
    have hm : 2*c ∣ (2*a+2)*c := ⟨a+1, by ring⟩
    refine (not_lt_of_ge (h.2 _ hj)) (beats_right hc h.1 hj hm hlt ?_)
    unfold d at htop'
    push_cast at htop' ⊢
    linarith only [htop']

end InverseIndex
end

section
namespace InverseIndex

def stepValue (L T r : ℚ) : ℚ :=
  L - 5/2*r - T/((r+2)*(r+4))

theorem block_step {N c q r : ℕ} (h : q*c+r+2 ≤ N) :
    blockScore N c q (r+2) - blockScore N c q r =
      stepValue (((N - q*c : ℕ) : ℚ)/2 - 5/2 - 2*nextSlot q - 2*q*gain c)
        (2 * (((N - q*c : ℕ) : ℚ) - nextSlot q + 2)) r := by
  have hp : (N - (q*c+(r+2))) % 2 = (N - (q*c+r)) % 2 := by omega
  unfold blockScore pathScore stepValue
  dsimp only
  rw [hp, Nat.cast_sub (show q*c+(r+2) ≤ N by omega),
    Nat.cast_sub (show q*c+r ≤ N by omega), Nat.cast_sub (show q*c ≤ N by omega)]
  generalize gain c = G
  unfold gain
  push_cast
  field_simp
  ring

private theorem step_strict {L T a b d : ℚ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d)
    (ht : 0 < T) (hl : 0 ≤ stepValue L T a) (hr : 0 ≤ stepValue L T d) :
    0 < stepValue L T b := by
  have hb := ha.trans_lt hab
  have hd := hb.trans hbd
  have had := hab.trans hbd
  have gap :
      (d-b)*(T/((a+2)*(a+4))) + (b-a)*(T/((d+2)*(d+4))) - (d-a)*(T/((b+2)*(b+4))) =
      T*(d-b)*(b-a)*(d-a)*(a*b+a*d+b*d+6*a+6*b+6*d+28) /
        ((a+2)*(a+4)*(b+2)*(b+4)*(d+2)*(d+4)) := by
    field_simp
    ring
  have hgap : 0 < (d-b)*(T/((a+2)*(a+4))) + (b-a)*(T/((d+2)*(d+4))) -
      (d-a)*(T/((b+2)*(b+4))) := by
    rw [gap]
    have := sub_pos.mpr hbd
    have := sub_pos.mpr hab
    have := sub_pos.mpr had
    positivity
  have hleft := mul_nonneg (sub_nonneg.mpr hbd.le) hl
  have hright := mul_nonneg (sub_nonneg.mpr hab.le) hr
  suffices h : 0 < (d-a) * stepValue L T b from
    pos_of_mul_pos_right h (sub_nonneg.mpr had.le)
  unfold stepValue at hleft hright ⊢
  linarith only [hleft, hright, hgap]

theorem block_strict {N c q a b d : ℕ} (ha : a < b) (hb : b < d)
    (hd : q*c+d+2 ≤ N) (hx : nextSlot q ≤ N - q*c)
    (hl : blockScore N c q a ≤ blockScore N c q (a+2))
    (hr : blockScore N c q d ≤ blockScore N c q (d+2)) :
    blockScore N c q b < blockScore N c q (b+2) := by
  rw [← sub_nonneg, block_step (by omega)] at hl
  rw [← sub_nonneg, block_step hd] at hr
  rw [← sub_pos, block_step (by omega)]
  have h : (nextSlot q : ℚ) ≤ ((N - q*c : ℕ) : ℚ) := by exact_mod_cast hx
  exact step_strict (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by linarith) hl hr

end InverseIndex
end

section
namespace InverseIndex

def goodSteps (N c q m : ℕ) : Finset ℕ :=
  (Finset.range (m+1)).filter (fun a =>
    a+2 ≤ m ∧ blockScore N c q a ≤ blockScore N c q (a+2))

def five (N c q m : ℕ) : Finset ℕ :=
  let j := (goodSteps N c q m).sup id
  {0, 1, j, j+1, j+2}

theorem five_card (N c q m : ℕ) : (five N c q m).card ≤ 5 := by
  unfold five
  dsimp only
  iterate 4
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

private theorem goodSteps_sup_mem {N c q m a : ℕ} (ha : a ∈ goodSteps N c q m) :
    (goodSteps N c q m).sup id ∈ goodSteps N c q m := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (goodSteps N c q m) ⟨a, ha⟩ id
  rw [he]
  exact hi

theorem block_strict_before_sup {N c q m a b : ℕ} (hd : q*c+m ≤ N)
    (hx : nextSlot q ≤ N-q*c) (ha : a ∈ goodSteps N c q m)
    (hab : a < b) (hb : b < (goodSteps N c q m).sup id) :
    b+2 ≤ m ∧ blockScore N c q b < blockScore N c q (b+2) := by
  obtain ⟨hj, hstep⟩ := (Finset.mem_filter.mp (goodSteps_sup_mem ha)).2
  exact ⟨by omega, block_strict hab hb (by omega) hx (Finset.mem_filter.mp ha).2.2 hstep⟩

/-- Starting from any good step, membership is a monotone cutoff test for the last one. -/
theorem mem_goodSteps_iff_le_sup {N c q m a b : ℕ} (hd : q*c+m ≤ N)
    (hx : nextSlot q ≤ N-q*c) (ha : a ∈ goodSteps N c q m) (hab : a ≤ b) :
    b ∈ goodSteps N c q m ↔ b ≤ (goodSteps N c q m).sup id := by
  refine ⟨fun hb => Finset.le_sup (f := id) hb, fun hb => ?_⟩
  rcases hab.eq_or_lt with rfl | hab
  · exact ha
  rcases hb.eq_or_lt with h | hb
  · rw [h]
    exact goodSteps_sup_mem ha
  obtain ⟨hle, hlt⟩ := block_strict_before_sup hd hx ha hab hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle, hlt.le⟩

theorem mem_five {N c q m r : ℕ} (hd : q*c+m ≤ N) (hx : nextSlot q ≤ N-q*c)
    (hr : r ≤ m) (hbest : ∀ a, a ≤ m → blockScore N c q a ≤ blockScore N c q r) :
    r ∈ five N c q m := by
  simp only [five, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : r < 2
  · omega
  have ha : r-2 ∈ goodSteps N c q m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r)]
    exact hbest _ (by omega)
  have hlo : r-2 ≤ (goodSteps N c q m).sup id := Finset.le_sup (f := id) ha
  have hhi : (goodSteps N c q m).sup id ≤ r := by
    by_contra! hb
    obtain ⟨hle, hlt⟩ := block_strict_before_sup hd hx ha (by omega : r-2 < r) hb
    exact hlt.not_ge (hbest _ hle)
  omega

end InverseIndex
end

section
/-! A uniform list of at most ten candidates for the number of extra leaves. -/
namespace InverseIndex
open Finset

theorem feasible_diameter {N c K : ℕ} (hc : 2 ≤ c) (hf : feasible N c K) :
    K + 2 ≤ N ∧ K ≤ c*(N-K-1) := by
  obtain ⟨hmin, hmax⟩ := hf
  have ht := (Nat.le_div_iff_mul_le (show 0 < c+1 by omega)).mp hmax
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K c] at ht
  have hh : K + 1 ≤ N-1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have eq : N-1 = K+(N-K-1) := by omega
  rw [eq, Nat.mul_add] at ht
  omega

theorem feasible_of_leaves {D c K : ℕ} (hD : 2 ≤ D) (hmin : c ≤ K)
    (hmax : K ≤ c*(D-1)) : feasible (D+K) c K := by
  refine ⟨hmin, (Nat.le_div_iff_mul_le (by omega : 0 < c+1)).mpr ?_⟩
  rw [show D+K-1 = K+(D-1) by omega, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm K c, Nat.mul_add]
  omega

private theorem stagger_next (q : ℕ) : stagger (q+1) = stagger q + nextSlot q := by
  unfold stagger nextSlot
  rcases Nat.even_or_odd q with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, ← two_mul, show (2*i+1)^2 = 4*(i^2+i)+1 by ring,
      show (2*i+1+1)^2 = 4*(i^2+2*i+1) by ring]
    omega
  · rw [hi, show (2*i+1+1+1)^2 = 4*(i^2+3*i+2)+1 by ring,
      show (2*i+1+1)^2 = 4*(i^2+2*i+1) by ring]
    omega

/-- Either copy of a block boundary gives the correct score. -/
theorem score_block {c r : ℕ} (N q : ℕ) (hc : 2 ≤ c) (hr : r ≤ c) :
    score N c (q*c+r) = blockScore N c q r := by
  rcases hr.eq_or_lt with rfl | ht
  · rw [score, show q*r+r = (q+1)*r by ring, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    unfold blockScore
    simp only [Nat.add_zero, Nat.succ_mul, stagger_next, show gain 0 = 0 by norm_num [gain]]
    push_cast
    ring
  · rw [score, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht,
      Nat.mul_comm q c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]

def width (N c q : ℕ) := min c (cap N c - q*c)

def inBlock (N c q : ℕ) : Finset ℕ :=
  ((five N c q (width N c q)).filter (fun r => r ≤ width N c q)).image (fun r => q*c+r)

def candidates (N c : ℕ) : Finset ℕ :=
  let q := 2 * anchor N c
  (inBlock N c q ∪ inBlock N c (q+1)).filter fun K => c ≤ K ∧ K ≤ cap N c

def selected (N c : ℕ) : Finset ℕ :=
  (candidates N c).filter fun K => ∀ J ∈ candidates N c, score N c J ≤ score N c K

def diameters (n Δ : ℕ) : Finset ℕ :=
  (selected (n-1) (Δ-2)).image fun K => n-1-K

theorem inBlock_card (N c q : ℕ) : (inBlock N c q).card ≤ 5 := by
  unfold inBlock
  exact card_image_le.trans ((card_filter_le _ _).trans (five_card ..))

theorem candidates_card (N c : ℕ) : (candidates N c).card ≤ 10 := by
  unfold candidates
  dsimp only
  apply (card_filter_le _ _).trans
  exact (card_union_le _ _).trans (Nat.add_le_add (inBlock_card ..) (inBlock_card ..))

theorem diameters_card (n Δ : ℕ) : (diameters n Δ).card ≤ 10 :=
  card_image_le.trans ((card_filter_le _ _).trans (candidates_card ..))

private theorem best_block {N c K q : ℕ} (hc : 2 ≤ c) (h : best N c K)
    (hq : 1 ≤ q) (hlo : q*c ≤ K) (hhi : K ≤ q*c+c) : K ∈ inBlock N c q := by
  have hbase : c ≤ q*c := by simpa using Nat.mul_le_mul_right c hq
  have hcap := h.1.2
  have hsub : ∀ a, a ≤ width N c q → feasible N c (q*c+a) := by
    intro a ha
    unfold width at ha
    exact ⟨by omega, by omega⟩
  have hw := feasible_diameter hc (hsub _ le_rfl)
  have he := (feasible_diameter hc (hsub 0 (Nat.zero_le _))).2
  have hq' : q ≤ N - q*c - 1 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
    simpa only [Nat.add_zero, Nat.mul_comm c (N-q*c-1)] using he
  have hslot : nextSlot q ≤ N - q*c := by unfold nextSlot; omega
  have hr : K-q*c ≤ width N c q := by unfold width; omega
  have eq : q*c+(K-q*c) = K := by omega
  refine mem_image.mpr ⟨K-q*c, mem_filter.mpr ⟨mem_five (by omega) hslot hr ?_, hr⟩, eq⟩
  intro a ha
  rw [← score_block N q hc (ha.trans (min_le_left _ _)),
    ← score_block N q hc (hr.trans (min_le_left _ _)), eq]
  exact h.2 _ (hsub _ ha)

theorem best_mem {N c K : ℕ} (hc : 2 ≤ c) (h : best N c K) : K ∈ candidates N c := by
  let q := 2 * anchor N c
  have hwin : q*c ≤ K ∧ K ≤ (q+2)*c := best_window hc h
  refine mem_filter.mpr ⟨mem_union.mpr ?_, h.1⟩
  have hmin := h.1.1
  rw [Nat.add_mul, two_mul] at hwin
  by_cases hl : K < q*c+c
  · have hp : 1 ≤ q := by
      by_contra! he
      rw [show q = 0 by omega, Nat.zero_mul] at hl
      omega
    exact Or.inl (best_block hc h hp hwin.1 hl.le)
  · exact Or.inr (best_block (q := q+1) hc h (by omega)
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))

theorem best_exists {N c : ℕ} (_hc : 2 ≤ c) (hn : c+2 ≤ N) :
    ∃ K, best N c K := by
  have hlo : feasible N c c := by
    have hmax : c ≤ c*(N-c-1) := by
      simpa using Nat.mul_le_mul_left c (show 1 ≤ N-c-1 by omega)
    have hh := feasible_of_leaves (D := N-c) (by omega) le_rfl hmax
    rwa [Nat.sub_add_cancel (by omega : c ≤ N)] at hh
  obtain ⟨K, hk, hK⟩ := (Icc c (cap N c)).exists_max_image (score N c)
    ⟨c, mem_Icc.mpr hlo⟩
  exact ⟨K, mem_Icc.mp hk, fun J hJ => hK J (mem_Icc.mpr hJ)⟩

/-- Selecting the highest score in the short list preserves every tie. -/
theorem selected_iff {N c K : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) :
    K ∈ selected N c ↔ best N c K := by
  rw [selected, mem_filter]
  constructor
  · rintro ⟨hK, he⟩
    obtain ⟨J, hJ⟩ := best_exists hc hn
    exact ⟨(mem_filter.mp hK).2, fun I hI => (hJ.2 I hI).trans (he J (best_mem hc hJ))⟩
  · intro h
    exact ⟨best_mem hc h, fun J hJ => h.2 J (mem_filter.mp hJ).2⟩

end InverseIndex
end
