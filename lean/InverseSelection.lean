import InverseCandidates
import InverseDiameters

/-! A binary-search rule with at most nine final candidates. -/

section
/-! The two lists of five cannot both be full and disjoint. -/
namespace InverseIndex
open Finset

private theorem next_block_gap {C X Q S R : ℚ} (hc : 2 ≤ C) (hr : 0 ≤ R)
    (h : R+2 ≤ C) (hx : S ≤ X) :
    let G := C + 1/(C+2) - 1/2
    stepValue (X/2-5/2-2*S-2*(Q+1)*G) (2*(X-S+2)) R + 4 ≤
      stepValue ((X+C)/2-5/2-2*S-2*Q*G) (2*(X+C-S+2)) (C-2) := by
  have hC : 0 < C := by linarith
  have hd : (R+2)*(R+4) ≤ C*(C+2) :=
    mul_le_mul h (by linarith) (by linarith) hC.le
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2*(X-S+2) by linarith)
    (show 0 < (R+2)*(R+4) by positivity) hd
  have he :
      2*(X+C-S+2)/((C-2+2)*(C-2+4)) = 2*(X-S+2)/(C*(C+2)) + 2*(1/(C+2)) := by
    rw [sub_add_cancel, show C-2+4 = C+2 by ring]
    field_simp
    ring
  dsimp only [stepValue]
  rw [he]
  linarith only [hdiv, hr]

/-- A nonnegative two-step gain in the second block forces a strictly positive
two-step gain at the right end of the first. -/
theorem shared_endpoint {N c a : ℕ} (hc : 2 ≤ c)
    (hg : (goodSteps N c (2*a+1) (width N c (2*a+1))).Nonempty) :
    (2*a+1)*c ∈ inBlock N c (2*a) ∩ inBlock N c (2*a+1) := by
  let q := 2*a
  obtain ⟨r, hr⟩ := hg
  have h : r+2 ≤ width N c (q+1) ∧
      blockScore N c (q+1) r ≤ blockScore N c (q+1) (r+2) := (mem_filter.mp hr).2
  obtain ⟨hw, hs⟩ := h
  unfold width at hw
  have hb : (q+1)*c = q*c+c := Nat.succ_mul q c
  have hf : feasible N c ((q+1)*c+r) := ⟨by omega, by omega⟩
  have hN := (feasible_diameter hc hf).1
  have hb0 : feasible N c ((q+1)*c) := ⟨by omega, by omega⟩
  have h0 := (feasible_diameter hc hb0).2
  have hq : q+1 ≤ N-(q+1)*c-1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < c by omega)
    rwa [Nat.mul_comm (N-(q+1)*c-1) c]
  have hslot : nextSlot (q+1) = nextSlot q := by unfold nextSlot q; omega
  have ht : nextSlot q ≤ N-(q+1)*c := by unfold nextSlot; omega
  have hx : N-q*c = N-(q+1)*c+c := by omega
  have gap := next_block_gap (Q := (q : ℚ))
    (show (2:ℚ) ≤ c by exact_mod_cast hc) (Nat.cast_nonneg r)
    (show (r : ℚ)+2 ≤ c by exact_mod_cast (show r+2 ≤ c by omega))
    (show (nextSlot q : ℚ) ≤ ((N-(q+1)*c : ℕ) : ℚ) by exact_mod_cast ht)
  have hleft : blockScore N c q (c-2) ≤ blockScore N c q (c-2+2) := by
    rw [← sub_nonneg, block_step (by omega), hx, Nat.cast_add, Nat.cast_sub hc]
    rw [← sub_nonneg, block_step (by omega), hslot] at hs
    simp only [gain, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hs ⊢
    dsimp only at gap
    linarith only [hs, gap]
  have hwidth : width N c q = c := by unfold width; omega
  have hend : c-2 ∈ goodSteps N c q c :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hleft⟩
  have hj : (goodSteps N c q c).sup id = c-2 := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) hend)
    intro i hi
    have := (mem_filter.mp hi).2.1
    exact show i ≤ c-2 by omega
  change (q+1)*c ∈ inBlock N c q ∩ inBlock N c (q+1)
  refine mem_inter.mpr ⟨mem_image.mpr ⟨c, ?_, hb.symm⟩,
    mem_image.mpr ⟨0, mem_filter.mpr ⟨by simp [five], Nat.zero_le _⟩, by simp⟩⟩
  rw [hwidth]
  exact mem_filter.mpr ⟨by simp [five, hj, Nat.sub_add_cancel hc], le_rfl⟩

theorem candidates_card_nine (N : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    (candidates N c).card ≤ 9 := by
  let q := 2 * anchor N c
  have ha := inBlock_card N c q
  have hb := inBlock_card N c (q+1)
  unfold candidates
  dsimp only
  refine (card_filter_le _ _).trans ?_
  change (inBlock N c q ∪ inBlock N c (q+1)).card ≤ 9
  by_cases h : (goodSteps N c (q+1) (width N c (q+1))).Nonempty
  · have hp : 0 < (inBlock N c q ∩ inBlock N c (q+1)).card :=
      card_pos.mpr ⟨_, shared_endpoint hc h⟩
    have := card_union_add_card_inter (inBlock N c q) (inBlock N c (q+1))
    omega
  · have h0 := not_nonempty_iff_eq_empty.mp h
    have hs : five N c (q+1) (width N c (q+1)) ⊆ range 3 := by
      intro i hi
      simp [five,h0] at hi
      rw [mem_range]
      omega
    have hsmall : (inBlock N c (q+1)).card ≤ 3 := by
      unfold inBlock
      exact card_image_le.trans ((card_filter_le _ _).trans ((card_le_card hs).trans_eq
        (card_range _)))
    exact (card_union_le _ _).trans (by omega)

theorem diameters_card_nine {n Δ : ℕ} (h : 4 ≤ Δ) : (diameters n Δ).card ≤ 9 :=
  card_image_le.trans ((card_filter_le _ _).trans (candidates_card_nine _ (by omega)))

/-- Nine distinct final candidates can actually occur before the comparison. -/
theorem nine_example : (candidates 93 4).card = 9 := by decide +kernel

end InverseIndex
end

section
namespace InverseIndex

/-- Return the boundary of a true prefix of [lo,hi), with its predicate evaluation count. -/
def bisect (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let next := if p mid then bisect p fuel (mid + 1) hi else bisect p fuel lo mid
      (next.1, next.2 + 1)
    else (lo, 0)

theorem bisect_spec {p : ℕ → Prop} [DecidablePred p] {fuel lo hi : ℕ}
    (h : lo ≤ hi) (hw : hi - lo < 2 ^ fuel)
    (hm : ∀ i j, lo ≤ i → i ≤ j → j < hi → p j → p i) :
    let b := bisect p fuel lo hi
    lo ≤ b.1 ∧ b.1 ≤ hi ∧ b.2 ≤ fuel ∧
      ∀ i, lo ≤ i → i < hi → (p i ↔ i < b.1) := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    simp only [bisect]
    exact ⟨le_rfl, h, le_rfl, fun i hl hr => by omega⟩
  | succ fuel ih =>
    rw [pow_succ] at hw
    rw [bisect]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      let mid := (lo + hi) / 2
      have hmi : lo ≤ mid := by dsimp [mid]; omega
      have hmj : mid < hi := by dsimp [mid]; omega
      by_cases hp : p mid
      · obtain ⟨hl, hr, hc, hs⟩ := ih (lo := mid+1) (hi := hi) hmj
          (by dsimp [mid]; omega) (fun i j he => hm i j (by omega))
        simp only [ite_eq_left (show p ((lo + hi) / 2) from hp)]
        refine ⟨le_trans (by omega : lo ≤ mid+1) hl, hr, Nat.succ_le_succ hc, ?_⟩
        intro i he hf
        by_cases ht : i ≤ mid
        · exact iff_of_true (hm i mid he ht hmj hp) (lt_of_le_of_lt ht hl)
        · exact hs i (by omega) hf
      · obtain ⟨hl, hr, hc, hs⟩ := ih (lo := lo) (hi := mid) hmi
          (by dsimp [mid]; omega) (fun i j he hf hg => hm i j he hf (by omega))
        simp only [ite_eq_right (show ¬ p ((lo + hi) / 2) from hp)]
        refine ⟨hl, hr.trans hmj.le, Nat.succ_le_succ hc, ?_⟩
        intro i he hf
        by_cases ht : i < mid
        · exact hs i he ht
        · exact iff_of_false (fun hn => hp (hm mid i hmi (by omega) hf hn))
            (not_lt.mpr (hr.trans (by omega)))
    · rw [ite_eq_right hlt]
      exact ⟨le_rfl, h, Nat.zero_le _, fun i hl hr => by omega⟩

end InverseIndex
end

section
namespace InverseIndex

/-- Coefficient of the reciprocal term in the two-step difference. -/
def stepT (N c q : ℕ) : ℤ :=
  2 * (((N - q*c : ℕ) : ℤ) - nextSlot q + 2)

/-- The constant term of a two-step difference, scaled by 2(c+2). -/
def stepL (N c q : ℕ) : ℤ :=
  (((N - q*c : ℕ) : ℤ) - 5 - 4 * nextSlot q) * (c + 2 : ℤ) -
    2 * q * c * (2 * (c : ℤ) + 3)

/-- Integer tests for the sign and the trend of the two-step difference. -/
abbrev stepGood (N c q r : ℕ) : Prop :=
  2 * (c + 2 : ℤ) * stepT N c q ≤
    (stepL N c q - 5 * (c + 2 : ℤ) * r) * (r + 2 : ℤ) * (r + 4 : ℤ)

abbrev stepRising (N c q r : ℕ) : Prop :=
  5 * (r + 2 : ℤ) * (r + 3 : ℤ) * (r + 4 : ℤ) * (r + 5 : ℤ) ≤
    2 * stepT N c q * (2 * (r : ℤ) + 7)

private def delta (N c q r : ℕ) : ℚ :=
  stepValue ((stepL N c q : ℚ) / (2 * ((c : ℚ) + 2))) (stepT N c q) r

private theorem delta_eq {N c q r : ℕ} (hr : q*c+r+2 ≤ N) :
    delta N c q r = blockScore N c q (r+2) - blockScore N c q r := by
  rw [block_step hr]
  unfold delta stepT stepL gain
  push_cast
  congr 1
  field_simp
  ring

private theorem stepGood_iff (N c q r : ℕ) :
    stepGood N c q r ↔ 0 ≤ delta N c q r := by
  unfold stepGood delta stepValue
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

private theorem stepRising_iff (N c q r : ℕ) :
    stepRising N c q r ↔ delta N c q r ≤ delta N c q (r+1) := by
  unfold stepRising delta stepValue
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  generalize (stepL N c q : ℚ) / (2 * ((c : ℚ) + 2)) = L
  field_simp
  constructor <;> intro h <;> linarith only [h]

private theorem rising_prev {N c q : ℕ} (hx : nextSlot q ≤ N - q*c) (r : ℕ)
    (hr : stepRising N c q (r+1)) : stepRising N c q r := by
  rw [stepRising_iff] at hr ⊢
  have ht : 0 < (stepT N c q : ℚ) := by
    unfold stepT
    exact_mod_cast (show 0 < 2 * (((N - q*c : ℕ) : ℤ) - nextSlot q + 2) by omega)
  have he :
      (delta N c q (r+1) - delta N c q r) -
        (delta N c q (r+1+1) - delta N c q (r+1)) =
      6 * (stepT N c q : ℚ) /
        (((r : ℚ)+2)*(r+3 : ℚ)*(r+5 : ℚ)*(r+6 : ℚ)) := by
    unfold delta stepValue
    push_cast
    generalize (stepL N c q : ℚ) / (2 * ((c : ℚ) + 2)) = L
    field_simp
    ring
  have hp : 0 < (delta N c q (r+1) - delta N c q r) -
        (delta N c q (r+1+1) - delta N c q (r+1)) := by
    rw [he]
    positivity
  exact sub_nonneg.mp ((sub_nonneg.mpr hr).trans (sub_pos.mp hp).le)

private theorem rising_antitone {N c q : ℕ} (hx : nextSlot q ≤ N - q*c)
    {i j : ℕ} (hij : i ≤ j) : stepRising N c q j → stepRising N c q i := by
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j _ ih => exact fun h => ih (rising_prev hx j h)

private theorem delta_max {N c q p u : ℕ} (hp : p ≤ u)
    (hb : ∀ i, 0 ≤ i → i < u → (stepRising N c q i ↔ i < p))
    {r : ℕ} (hr : r ≤ u) : delta N c q r ≤ delta N c q p := by
  rcases le_total r p with h | h
  · clear hr
    exact Nat.decreasingInduction (motive := fun i _ => delta N c q i ≤ delta N c q p)
      (fun i hi ih => ((stepRising_iff N c q i).mp
        ((hb i (Nat.zero_le _) (hi.trans_le hp)).mpr hi)).trans ih) le_rfl h
  · induction r, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hn := mt (hb i (Nat.zero_le _) hr).mp (not_lt.mpr hi)
      exact (le_of_not_ge (mt (stepRising_iff N c q i).mpr hn)).trans (ih (by omega))

theorem stepGood_iff_mem {N c q m r : ℕ} (hd : q*c+m ≤ N) (hr : r+2 ≤ m) :
    stepGood N c q r ↔ r ∈ goodSteps N c q m := by
  rw [stepGood_iff, delta_eq (show q*c+r+2 ≤ N by omega), sub_nonneg]
  simp only [goodSteps, Finset.mem_filter, Finset.mem_range, hr,
    show r < m+1 by omega, true_and]

/-- The last nonnegative step (zero if absent) and the number of signed comparisons.
    The first search locates the rightmost peak. The second searches its right side. -/
def searchCutoff (N c q m : ℕ) : ℕ × ℕ :=
  if m < 2 then (0, 0) else
    let u := m - 2
    let fuel := u.log2 + 1
    let peak := bisect (stepRising N c q) fuel 0 u
    if stepGood N c q peak.1 then
      let last := bisect (fun i => stepGood N c q (i+1)) fuel peak.1 u
      (last.1, peak.2 + 1 + last.2)
    else (0, peak.2 + 1)

theorem searchCutoff_spec {N c q m : ℕ} (hd : q*c+m ≤ N) (hx : nextSlot q ≤ N-q*c) :
    (searchCutoff N c q m).1 = (goodSteps N c q m).sup id ∧
    (searchCutoff N c q m).2 ≤ 2 * ((m-2).log2 + 1) + 1 := by
  unfold searchCutoff
  by_cases hm : m < 2
  · rw [ite_eq_left hm]
    refine ⟨Nat.eq_zero_of_le_zero (Finset.sup_le (fun i hi => ?_)) |>.symm, Nat.zero_le _⟩
    have := (Finset.mem_filter.mp hi).2.1
    omega
  rw [ite_eq_right hm]
  let u := m - 2
  have hu : u + 2 = m := by dsimp [u]; omega
  let fuel := u.log2 + 1
  let peak := bisect (stepRising N c q) fuel 0 u
  have hw : u < 2 ^ fuel := Nat.lt_log2_self
  obtain ⟨_, hp, hc, hb⟩ := bisect_spec (p := stepRising N c q) (Nat.zero_le u)
    (show u - 0 < 2 ^ fuel by omega) (fun _ _ _ hij _ => rising_antitone hx hij)
  change peak.1 ≤ u at hp
  change peak.2 ≤ fuel at hc
  by_cases hg : stepGood N c q peak.1
  · have ha := (stepGood_iff_mem hd (show peak.1 + 2 ≤ m by omega)).mp hg
    let j := (goodSteps N c q m).sup id
    have hj : peak.1 ≤ j := Finset.le_sup (f := id) ha
    have hju : j ≤ u := by
      apply Finset.sup_le
      intro i hi
      have := (Finset.mem_filter.mp hi).2.1
      change i ≤ u
      omega
    have tail : ∀ i, peak.1 ≤ i → i < u → (stepGood N c q (i+1) ↔ i < j) := by
      intro i hi hiu
      rw [stepGood_iff_mem hd (show i+1+2 ≤ m by omega),
        mem_goodSteps_iff_le_sup hd hx ha (show peak.1 ≤ i+1 by omega)]
      exact Iff.rfl
    let last := bisect (fun i => stepGood N c q (i+1)) fuel peak.1 u
    obtain ⟨hl, hr, hcnt, hs⟩ := bisect_spec (p := fun i => stepGood N c q (i+1)) hp
      (show u - peak.1 < 2 ^ fuel by omega) (by
        intro i k hi hik hk h
        exact (tail i hi (by omega)).mpr (lt_of_le_of_lt hik ((tail k (by omega) hk).mp h)))
    change peak.1 ≤ last.1 at hl
    change last.1 ≤ u at hr
    change last.2 ≤ fuel at hcnt
    have he : last.1 = j := by
      rcases lt_trichotomy last.1 j with h | h | h
      · exact False.elim ((lt_irrefl last.1) ((hs _ hl (by omega)).mp
          ((tail _ hl (by omega)).mpr h)))
      · exact h
      · exact False.elim ((lt_irrefl j) ((tail _ hj (by omega)).mp
          ((hs _ hj (by omega)).mpr h)))
    dsimp only
    rw [ite_eq_left hg]
    exact ⟨he, show peak.2 + 1 + last.2 ≤ 2 * fuel + 1 by omega⟩
  · have hnone : (goodSteps N c q m).sup id ≤ 0 := by
      apply Finset.sup_le
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2.1
      have hgood := (stepGood_iff_mem hd hi').mpr hi
      apply False.elim
      apply hg
      exact (stepGood_iff _ _ _ _).mpr (((stepGood_iff _ _ _ _).mp hgood).trans
        (delta_max hp hb (by omega)))
    dsimp only
    rw [ite_eq_right hg]
    exact ⟨(Nat.eq_zero_of_le_zero hnone).symm, show peak.2 + 1 ≤ 2 * fuel + 1 by omega⟩

def searchFive (N c q m : ℕ) : Finset ℕ :=
  let j := (searchCutoff N c q m).1
  {0, 1, j, j+1, j+2}

theorem searchFive_eq {N c q m : ℕ} (hd : q*c+m ≤ N) (hx : nextSlot q ≤ N-q*c) :
    searchFive N c q m = five N c q m := by
  simp only [searchFive, five, (searchCutoff_spec hd hx).1]

end InverseIndex
end

section
namespace InverseIndex
open Finset

private theorem block_conditions {N c q : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N)
    (hb : q*c ≤ cap N c) :
    q*c + width N c q ≤ N ∧ nextSlot q ≤ N-q*c := by
  have ht : cap N c * (c+1) ≤ c*(N-1) :=
    Nat.div_mul_le_self (c * (N-1)) (c+1)
  have hcap : cap N c ≤ N-1 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c (N-1)] at ht
    omega
  have hq : q*c + q ≤ N-1 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
    rw [show (q*c+q)*c = q*c*(c+1) by ring, Nat.mul_comm (N-1) c]
    exact (Nat.mul_le_mul_right (c+1) hb).trans ht
  unfold width nextSlot
  omega

private theorem searchFive_width_eq {N c : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) (q : ℕ) :
    searchFive N c q (width N c q) = five N c q (width N c q) := by
  by_cases hb : q*c ≤ cap N c
  · obtain ⟨hd, hx⟩ := block_conditions hc hn hb
    exact searchFive_eq hd hx
  have hw : width N c q = 0 := by unfold width; omega
  have he : goodSteps N c q 0 = ∅ := by
    ext r
    simp [goodSteps]
  simp [hw, searchFive, five, searchCutoff, he]

def searchInBlock (N c q : ℕ) : Finset ℕ :=
  ((searchFive N c q (width N c q)).filter (fun r => r ≤ width N c q)).image (fun r => q*c+r)

def searchCandidates (N c : ℕ) : Finset ℕ :=
  let q := 2 * anchor N c
  (searchInBlock N c q ∪ searchInBlock N c (q+1)).filter fun K => c ≤ K ∧ K ≤ cap N c

theorem searchCandidates_eq {N c : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) :
    searchCandidates N c = candidates N c := by
  simp only [searchCandidates, candidates, searchInBlock, inBlock, searchFive_width_eq hc hn]

/-- Form the score table after merging blocks and removing duplicate leaf counts. -/
def scoredCandidates (N c : ℕ) : Finset (ℕ × ℚ) :=
  (searchCandidates N c).image (fun K => (K, score N c K))

theorem scoredCandidates_card {N c : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) :
    (scoredCandidates N c).card = (candidates N c).card := by
  rw [scoredCandidates, searchCandidates_eq hc hn]
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

def fastSelected (N c : ℕ) : Finset ℕ :=
  let rows := scoredCandidates N c
  (rows.filter (fun x => ∀ y ∈ rows, y.2 ≤ x.2)).image Prod.fst

private theorem select_table (s : Finset ℕ) (f : ℕ → ℚ) :
    let rows := s.image (fun K => (K, f K))
    (rows.filter (fun x => ∀ y ∈ rows, y.2 ≤ x.2)).image Prod.fst =
      s.filter (fun K => ∀ J ∈ s, f J ≤ f K) := by
  dsimp only
  ext K
  constructor
  · intro h
    obtain ⟨x, hx, hxK⟩ := mem_image.mp h
    obtain ⟨hx, hm⟩ := mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    change i = K at hxK
    subst K
    exact mem_filter.mpr ⟨hi, fun j hj => hm (j, f j) (mem_image.mpr ⟨j, hj, rfl⟩)⟩
  · intro h
    obtain ⟨hk, hm⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨(K, f K), mem_filter.mpr ⟨mem_image.mpr ⟨K, hk, rfl⟩, ?_⟩, rfl⟩
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact hm j hj

theorem fastSelected_eq {N c : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) :
    fastSelected N c = selected N c := by
  unfold fastSelected scoredCandidates selected
  rw [searchCandidates_eq hc hn]
  exact select_table (candidates N c) (score N c)

def fastDiameters (n Δ : ℕ) : Finset ℕ :=
  (fastSelected (n-1) (Δ-2)).image fun K => n-1-K

theorem fastDiameters_eq {n Δ : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ < n) :
    fastDiameters n Δ = diameters n Δ := by
  rw [fastDiameters, fastSelected_eq (by omega) (by omega), diameters]

/-- Sign queries used to locate the two cutoffs. -/
def cutoffQueries (N c : ℕ) : ℕ :=
  let q := 2 * anchor N c
  (searchCutoff N c q (width N c q)).2 +
    (searchCutoff N c (q+1) (width N c (q+1))).2

private theorem block_query_bound {N c : ℕ} (hc : 2 ≤ c) (hn : c+2 ≤ N) (q : ℕ) :
    (searchCutoff N c q (width N c q)).2 ≤ 2 * (c.log2 + 1) + 1 := by
  by_cases hb : q*c ≤ cap N c
  · obtain ⟨hd, hx⟩ := block_conditions hc hn hb
    have hw : width N c q - 2 ≤ c := by unfold width; omega
    have hl : (width N c q - 2).log2 < c.log2 + 1 := by
      by_cases hz : width N c q - 2 = 0
      · simp [hz]
      exact (Nat.log2_lt hz).mpr (lt_of_le_of_lt hw Nat.lt_log2_self)
    have := (searchCutoff_spec hd hx).2
    omega
  have hw : width N c q = 0 := by unfold width; omega
  simp [hw, searchCutoff]

theorem fastDiameters_spec {n Δ : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ < n) :
    fastDiameters n Δ = diameters n Δ ∧
    (scoredCandidates (n-1) (Δ-2)).card ≤ 10 ∧
    cutoffQueries (n-1) (Δ-2) ≤ 4 * ((Δ-2).log2 + 1) + 2 := by
  have hc : 2 ≤ Δ-2 := by omega
  have ho : Δ-2+2 ≤ n-1 := by omega
  refine ⟨fastDiameters_eq hΔ hn, ?_, ?_⟩
  · rw [scoredCandidates_card hc ho]
    exact candidates_card _ _
  · unfold cutoffQueries
    dsimp only
    have h₀ := block_query_bound hc ho (2 * anchor (n-1) (Δ-2))
    have h₁ := block_query_bound hc ho (2 * anchor (n-1) (Δ-2) + 1)
    omega

end InverseIndex
end

section
namespace InverseIndex

/-- The fast rule characterizes all winning diameters on each given vertex set. -/
theorem fast_maximizing_diameters (V : Type*) [Fintype V] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hn : Δ < Fintype.card V) (D : ℕ) :
    D ∈ fastDiameters (Fintype.card V) Δ ↔
      ∃ G : SimpleGraph V, Winner G Δ ∧ diameter G = D := by
  rw [fastDiameters_eq hΔ hn]
  exact maximizing_diameters V hΔ hn D

/-- The exact answer, the number of distinct candidate scores, and the number of
integer sign queries used to compute the two cutoffs. -/
theorem diameter_rule {n Δ : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ < n) :
    (scoredCandidates (n-1) (Δ-2)).card ≤ 9 ∧
    cutoffQueries (n-1) (Δ-2) ≤ 4 * ((Δ-2).log2 + 1) + 2 ∧
    (fastDiameters n Δ).Nonempty ∧ (fastDiameters n Δ).card ≤ 9 ∧
    ∀ D, D ∈ fastDiameters n Δ ↔ ∃ G : SimpleGraph (Fin n), Winner G Δ ∧ diameter G = D := by
  have hc : 2 ≤ Δ-2 := by omega
  have ho : Δ-2+2 ≤ n-1 := by omega
  obtain ⟨he, _, hcount⟩ := fastDiameters_spec hΔ hn
  obtain ⟨hne, _, hall⟩ := classification hΔ hn
  rw [he, scoredCandidates_card hc ho]
  exact ⟨candidates_card_nine _ hc, hcount, hne, diameters_card_nine hΔ, hall⟩

end InverseIndex
end
