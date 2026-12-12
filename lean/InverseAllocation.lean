import InverseTree

/-! Spine weights, concentration and realization of leaf allocations. -/

section
namespace InverseIndex
open Finset

/-- Rank the interior vertices from both endpoints inwards, breaking ties to the left. -/
def rankAt (D i : ℕ) : ℕ := if i ≤ D-i then 2*(i-1) else 2*(D-i-1)+1

theorem posAt_spec {D j : ℕ} (hj : j < D-1) :
    0 < posAt D j ∧ posAt D j < D ∧ rankAt D (posAt D j) = j ∧
    max (posAt D j) (D-posAt D j) + nextSlot j = D := by
  unfold rankAt posAt nextSlot
  split_ifs <;> omega

theorem rankAt_spec {D i : ℕ} (hi : 0 < i) (hi' : i < D) :
    rankAt D i < D-1 ∧ posAt D (rankAt D i) = i := by
  unfold posAt rankAt
  split_ifs <;> omega

theorem sum_positions {M : Type*} [AddCommMonoid M] (D : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.Ico 1 D, f i) = ∑ j ∈ Finset.range (D-1), f (posAt D j) := by
  symm
  refine sum_nbij' (posAt D) (rankAt D) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hl, hr, _⟩ := posAt_spec (mem_range.mp hj)
    exact mem_Ico.mpr ⟨hl, hr⟩
  · intro i hi
    obtain ⟨hl, hr⟩ := mem_Ico.mp hi
    exact mem_range.mpr (rankAt_spec hl hr).1
  · intro j hj
    exact (posAt_spec (mem_range.mp hj)).2.2.1
  · intro i hi
    obtain ⟨hl, hr⟩ := mem_Ico.mp hi
    exact (rankAt_spec hl hr).2

theorem sum_path {M : Type*} [AddCommMonoid M] {D : ℕ} (hD : 0 < D) (f : ℕ → M) :
    (∑ i ∈ Finset.range (D+1), f i) = f 0 + f D +
      ∑ j ∈ Finset.range (D-1), f (posAt D j) := by
  have h : range D = insert 0 (Ico 1 D) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [sum_range_succ, h, sum_insert (by simp), sum_positions, add_right_comm]

end InverseIndex
end

section
namespace InverseIndex
open Finset

private theorem stagger_even (i : ℕ) : stagger (2*i) = i^2+i := by
  unfold stagger
  rw [show (2*i+1)^2 = 4*(i^2+i)+1 by ring]
  omega

private theorem stagger_odd (i : ℕ) : stagger (2*i+1) = (i+1)^2 := by
  unfold stagger
  rw [show (2*i+1+1)^2 = 4*(i+1)^2 by ring]
  omega

theorem sum_slots (q : ℕ) : (∑ j ∈ range q, nextSlot j) = stagger q := by
  induction q with
  | zero => simp [stagger]
  | succ q ih =>
    rw [sum_range_succ, ih]
    unfold nextSlot
    rcases Nat.even_or_odd q with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi, ← two_mul, stagger_even, stagger_odd, show 2*i/2 = i by omega]
      ring
    · rw [hi, show 2*i+1+1 = 2*(i+1) by omega, stagger_even, stagger_odd]
      omega

private theorem sum_weight (D q : ℕ) :
    (∑ j ∈ range q, weight D j) = (q : ℚ) * (D : ℚ) - (stagger q : ℚ) := by
  simp only [weight, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Nat.cast_sum, sum_slots]

theorem path_weight {D : ℕ} (hD : 2 ≤ D) :
    2 * (D : ℚ) + (∑ j ∈ range (D-1), weight D j) / 2 = pathScore D := by
  rw [sum_weight]
  unfold pathScore
  rcases Nat.even_or_odd (D-1) with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi, ← two_mul i, stagger_even, show D%2 = 1 by omega, show D = 2*i+1 by omega]
    push_cast
    ring
  · rw [hi, stagger_odd, show D%2 = 0 by omega, show D = 2*i+2 by omega]
    push_cast
    ring

/-- The slot at K/c may be just outside the range. Extending by one zero
allows the last term to include that case. -/
private theorem sum_fill {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ j, f j 0 = 0) {c K n : ℕ} (hc : 0 < c) (hmax : K ≤ c*n) :
    (∑ j ∈ range n, f j (fill c K j)) =
      (∑ j ∈ range (K/c), f j c) + f (K/c) (K%c) := by
  let q := K/c
  have hq : q*c ≤ K := Nat.div_mul_le_self K c
  have hqn : q ≤ n := Nat.le_of_mul_le_mul_right (hq.trans (by rwa [Nat.mul_comm] at hmax)) hc
  have hzero : ∀ j, K ≤ j*c → f j (fill c K j) = 0 := by
    intro j hj
    simp [fill, Nat.sub_eq_zero_of_le hj, hf]
  have hk : q*c + K%c = K := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlast : fill c K q = K%c := by
    unfold fill
    have := Nat.mod_lt K hc
    omega
  calc
    _ = ∑ j ∈ range (n+1), f j (fill c K j) := by
      rw [sum_range_succ, hzero n (by rwa [Nat.mul_comm]), add_zero]
    _ = ∑ j ∈ range (q+1), f j (fill c K j) := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ hqn))
      intro j _ hj
      apply hzero
      have h : q+1 ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj)
      have hm := Nat.mul_le_mul_right c h
      rw [Nat.add_mul, Nat.one_mul] at hm
      have := Nat.mod_lt K hc
      omega
    _ = _ := by
      rw [sum_range_succ, hlast]
      apply congrArg (· + f q (K%c))
      apply sum_congr rfl
      intro j hj
      have hm := Nat.mul_le_mul_right c (Nat.succ_le_of_lt (mem_range.mp hj))
      rw [Nat.succ_mul] at hm
      rw [fill, min_eq_left (by omega)]

theorem fill_admissible {D c K : ℕ} (hc : 2 ≤ c) (hD : 2 ≤ D) (hmin : c ≤ K)
    (hmax : K ≤ c*(D-1)) : Admissible D c K (fill c K) := by
  refine ⟨fun _ _ => min_le_left _ _, ?_, 0, mem_range.mpr (by omega), ?_⟩
  · have h := sum_fill (fun _ k => k) (fun _ => rfl) (by omega : 0 < c) hmax
    simpa only [sum_const, card_range, smul_eq_mul, Nat.mul_comm (K/c), Nat.div_add_mod] using h
  · simp [fill, min_eq_left hmin]

theorem fill_score {D c K : ℕ} (hc : 2 ≤ c) (_hD : 2 ≤ D) (_hmin : c ≤ K)
    (hmax : K ≤ c*(D-1)) :
    pathScore D + (K : ℚ) + extra D (fill c K) = score (D+K) c K := by
  have h := sum_fill (fun j k => gain k * weight D j)
    (by intro j; norm_num [gain]) (by omega : 0 < c) hmax
  have hk : K/c*c + K%c = K := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← mul_sum, sum_weight] at h
  unfold extra score blockScore
  rw [h]
  simp only [hk, Nat.add_sub_cancel, weight, add_assoc]

end InverseIndex
end

section
/-! Concentrating the mass maximizes every prefix of gains. Summation by
parts then gives the comparison for the diameter weights. -/
namespace InverseIndex
open Finset

private lemma gain_zero : gain 0 = 0 := by
  norm_num [gain]

private lemma gain_mono : Monotone gain := by
  have form (x : ℕ) : gain x = (x : ℚ) * (1 - 1 / (2 * ((x : ℚ) + 2))) := by
    unfold gain
    field_simp
    ring
  intro x y h
  rw [form, form]
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast h
  apply mul_le_mul hxy _ _ (by positivity)
  · exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith)) _
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℚ) x]

private lemma gain_nonneg (x : ℕ) : 0 ≤ gain x :=
  gain_zero.ge.trans (gain_mono (Nat.zero_le x))

-- At fixed sum, moving both inputs outwards decreases the product of
-- the two denominators and leaves the combined numerator unchanged.
private lemma gain_spread {x y a b : ℕ} (hax : a ≤ x) (hay : a ≤ y)
    (hs : x + y = a + b) : gain x + gain y ≤ gain a + gain b := by
  have hx : (a : ℚ) ≤ x := by exact_mod_cast hax
  have hy : (a : ℚ) ≤ y := by exact_mod_cast hay
  have he : (x : ℚ) + y = (a : ℚ) + b := by exact_mod_cast hs
  have den : ((a : ℚ) + 2) * (b + 2) ≤ ((x : ℚ) + 2) * (y + 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      congrArg (fun t : ℚ => (a + 2) * t) he]
  have combine (u v : ℕ) :
      gain u + gain v = (u : ℚ) + v - 1 +
        ((u : ℚ) + v + 4) / (((u : ℚ) + 2) * (v + 2)) := by
    unfold gain
    field_simp
    ring
  rw [combine, combine, he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) den)

-- Remove the last entry from the budget of q full slots and one
-- partial slot. If the partial slot is too small, open one full slot.
private lemma gain_budget {c n q r : ℕ} {k : ℕ → ℕ}
    (hk : ∀ j ∈ range n, k j ≤ c) (hr : r ≤ c)
    (h : ∑ j ∈ range n, k j ≤ q * c + r) :
    ∑ j ∈ range n, gain (k j) ≤ (q : ℚ) * gain c + gain r := by
  induction n generalizing q r with
  | zero =>
    rw [sum_range_zero]
    exact add_nonneg (mul_nonneg (by positivity) (gain_nonneg _)) (gain_nonneg _)
  | succ n ih =>
    rw [sum_range_succ] at h ⊢
    have hk' : ∀ j ∈ range n, k j ≤ c :=
      fun j hj => hk j (range_mono (Nat.le_succ n) hj)
    have hn := hk n (mem_range.mpr (Nat.lt_succ_self n))
    by_cases hx : k n ≤ r
    · have he := ih (q := q) (r := r - k n) hk' (by omega) (by omega)
      have hs := gain_spread (x := r - k n) (y := k n) (a := 0) (b := r)
        (by omega) (by omega) (by omega)
      rw [gain_zero] at hs
      linarith
    · cases q with
      | zero => simp only [zero_mul] at h; omega
      | succ q =>
        rw [Nat.succ_mul] at h
        have he := ih (q := q) (r := c + r - k n) hk' (by omega) (by omega)
        have hs := gain_spread (x := c + r - k n) (y := k n) (a := r) (b := c)
          (by omega) (by omega) (by omega)
        rw [Nat.cast_succ]
        linarith

private lemma fill_budget (c K n : ℕ) :
    ∃ q r : ℕ, r ≤ c ∧ min K (n * c) = q * c + r ∧
      ∑ j ∈ range n, gain (fill c K j) = (q : ℚ) * gain c + gain r := by
  induction n with
  | zero => exact ⟨0, 0, by simp [gain_zero]⟩
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul]
    by_cases h : K ≤ n * c
    · obtain ⟨q, r, hr, hm, hg⟩ := ih
      refine ⟨q, r, hr, by omega, ?_⟩
      rw [hg, show fill c K n = 0 by unfold fill; omega, gain_zero, add_zero]
    · refine ⟨n, fill c K n, min_le_left _ _, by unfold fill; omega, ?_⟩
      have full : ∀ j ∈ range n, fill c K j = c := by
        intro j hj
        have hjc := Nat.mul_le_mul_right c (Nat.succ_le_of_lt (mem_range.mp hj))
        rw [Nat.succ_mul] at hjc
        unfold fill
        omega
      have hsum : ∑ j ∈ range n, gain (fill c K j) = ∑ _j ∈ range n, gain c :=
        sum_congr rfl fun j hj => congrArg gain (full j hj)
      rw [hsum, sum_const, card_range, nsmul_eq_mul]

private lemma gain_prefix {D c K : ℕ} {k : ℕ → ℕ} (hk : Admissible D c K k)
    (n : ℕ) (hn : n ≤ D - 1) :
    ∑ j ∈ range n, gain (k j) ≤ ∑ j ∈ range n, gain (fill c K j) := by
  have hcap : ∀ j ∈ range n, k j ≤ c := fun j hj => hk.1 j (range_mono hn hj)
  obtain ⟨q, r, hr, hm, hg⟩ := fill_budget c K n
  rw [hg]
  apply gain_budget hcap hr
  rw [← hm]
  apply le_min
  · rw [← hk.2.1]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => Nat.zero_le _)
  · calc
      _ ≤ ∑ _j ∈ range n, c := sum_le_sum hcap
      _ = n * c := by rw [sum_const, card_range, smul_eq_mul]

-- Subtract the next weight from every term in the prefix. Extending
-- the prefix adds a nonnegative multiple of the new prefix sum.
private lemma weighted_prefix {f g w : ℕ → ℚ} {N : ℕ}
    (h : ∀ n ≤ N, ∑ j ∈ range n, f j ≤ ∑ j ∈ range n, g j)
    (hw : Antitone w) (hN : 0 ≤ w N) :
    ∑ j ∈ range N, f j * w j ≤ ∑ j ∈ range N, g j * w j := by
  have step (n : ℕ) (hn : n ≤ N) :
      (∑ j ∈ range n, f j * w j) - (∑ j ∈ range n, f j) * w n ≤
      (∑ j ∈ range n, g j * w j) - (∑ j ∈ range n, g j) * w n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := mul_le_mul_of_nonneg_right (h (n+1) hn)
        (sub_nonneg.mpr (hw (Nat.le_succ n)))
      simp only [sum_range_succ] at hm ⊢
      linarith only [ih (by omega), hm]
  linarith only [step N le_rfl, mul_le_mul_of_nonneg_right (h N le_rfl) hN]

theorem extra_le_fill {D c K : ℕ} {k : ℕ → ℕ} (hc : 2 ≤ c) (hk : Admissible D c K k) :
    extra D k ≤ extra D (fill c K) := by
  -- The prefix comparison works for every capacity, including the stated range.
  have _ := hc
  unfold extra
  apply weighted_prefix (f := fun j => gain (k j)) (g := fun j => gain (fill c K j))
    (w := weight D) (gain_prefix hk)
  · intro i j hij
    unfold weight
    apply sub_le_sub_left
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.div_le_div_right hij) 1)
  · obtain ⟨j, hj, _⟩ := hk.2.2
    have hj' := mem_range.mp hj
    unfold weight
    apply sub_nonneg.mpr
    apply Nat.cast_le.mpr
    unfold nextSlot
    omega

end InverseIndex
end

section
namespace InverseIndex
open TreeIndex Finset

variable {V : Type*} [Fintype V] {P : Profile V} {s : ℕ → V} {c : ℕ}

private theorem cat_parent (hb : P.Balanced) (hs : P.Shape s) (hcat : Caterpillar P)
    {x : V} (hx : 0 < P.c x) : P.t x = 0 ∧ 0 < P.i x ∧ P.i x < P.D := by
  have hm : x ∈ P.cell (P.i x) (P.t x) := by simp [Profile.cell]
  have h : P.c x ≤ (P.cell (P.i x) (P.t x + 1)).card := by
    rw [← hb]
    exact single_le_sum (f := P.c) (fun _ _ => Nat.zero_le _) hm
  obtain ⟨y, hy⟩ := card_pos.mp (hx.trans_le h)
  obtain ⟨hi, ht⟩ := (mem_filter.mp hy).2
  have := hs.bounds y
  have := hcat y
  omega

private theorem cat_base (hs : P.Shape s) {i : ℕ} (hi : i ≤ P.D) :
    P.cell i 0 = {s i} := by
  ext x
  simp only [Profile.cell, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    exact (hs.unique x ht).trans (congrArg s h)
  · rintro rfl
    exact hs.base i hi

private theorem cat_fiber {M : Type*} [AddCommMonoid M] (hb : P.Balanced)
    (hs : P.Shape s) (hcat : Caterpillar P) (f : ℕ → ℕ → M) {i : ℕ} (hi : i ≤ P.D) :
    (∑ x ∈ univ.filter (fun x => P.i x = i), f (P.ecc x) (P.deg x)) =
      f (max i (P.D-i)) (P.deg (s i)) + P.c (s i) • f (max i (P.D-i)+1) 1 := by
  have hc : P.c (s i) = (P.cell i 1).card := by
    simpa only [cat_base hs hi, sum_singleton] using hb i 0
  have hsplit : (univ.filter (fun x => P.i x = i)).filter (fun x => ¬ P.t x = 0) =
      P.cell i 1 := by
    ext x
    have := hcat x
    simp only [Profile.cell, mem_filter, mem_univ, true_and]
    omega
  rw [← sum_filter_add_sum_filter_not _ (fun x => P.t x = 0), hsplit, filter_filter]
  change (∑ x ∈ P.cell i 0, _) + _ = _
  rw [cat_base hs hi, sum_singleton, hc]
  congr 1
  · simp [Profile.ecc, Profile.left, Profile.right, (hs.base i hi).1, (hs.base i hi).2]
  · rw [← sum_const]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨hi', ht⟩ := (mem_filter.mp hx).2
    have hz : P.c x = 0 := by
      by_contra! h
      have := (cat_parent hb hs hcat (Nat.pos_of_ne_zero h)).1
      omega
    have he : P.ecc x = max i (P.D-i)+1 := by
      unfold Profile.ecc Profile.left Profile.right
      omega
    simp [he, Profile.deg, ht, hz]

private theorem cat_total {M : Type*} [AddCommMonoid M] (hb : P.Balanced)
    (hs : P.Shape s) (hcat : Caterpillar P) (f : ℕ → ℕ → M) :
    (∑ x, f (P.ecc x) (P.deg x)) = f P.D 1 + f P.D 1 +
      ∑ j ∈ range (P.D-1),
        let i := posAt P.D j
        let k := P.c (s i)
        let w := max i (P.D-i)
        f w (2+k) + k • f (w+1) 1 := by
  have hm : ∀ x ∈ (univ : Finset V), P.i x ∈ range (P.D+1) := by
    intro x _
    have := hs.bounds x
    exact mem_range.mpr (by omega)
  have hz (i : ℕ) (hi : i = 0 ∨ i = P.D) : P.c (s i) = 0 := by
    have := (hs.base i (by omega)).1
    by_contra! h
    have := cat_parent hb hs hcat (Nat.pos_of_ne_zero h)
    omega
  rw [← sum_fiberwise_of_maps_to hm, sum_path hs.pos]
  rw [cat_fiber hb hs hcat f (Nat.zero_le P.D), cat_fiber hb hs hcat f le_rfl]
  congr 1
  · simp [Profile.deg, (hs.base 0 (Nat.zero_le P.D)).1, (hs.base P.D le_rfl).1,
      hz 0 (.inl rfl), hz P.D (.inr rfl)]
  · refine sum_congr rfl ?_
    intro j hj
    obtain ⟨hl, hr, _⟩ := posAt_spec (mem_range.mp hj)
    rw [cat_fiber hb hs hcat f hr.le]
    simp only [Profile.deg, (hs.base _ hr.le).1, (hs.base _ hr.le).2, hl, hr,
      and_self, ite_true]

private theorem cat_column {D j : ℕ} (hj : j < D-1) (k : ℕ) :
    let w := max (posAt D j) (D - posAt D j)
    (w : ℚ) / ((2+k : ℕ) : ℚ) + k • (((w+1 : ℕ) : ℚ) / 1) =
      weight D j / 2 + (k : ℚ) + gain k * weight D j := by
  dsimp only
  have h : ((max (posAt D j) (D - posAt D j) : ℕ) : ℚ) = weight D j := by
    unfold weight
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (posAt_spec hj).2.2.2
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_add, h]
  unfold gain
  push_cast
  rw [add_comm (2 : ℚ) (k : ℚ)]
  ring

private theorem cat_score {G : SimpleGraph V} (hb : P.Balanced) (hs : P.Shape s)
    (hcat : Caterpillar P) (hd : DataOf G P) (hD : 2 ≤ P.D) :
    let k := fun j => P.c (s (posAt P.D j))
    index G = pathScore P.D + ((∑ j ∈ range (P.D-1), k j : ℕ) : ℚ) + extra P.D k := by
  let k := fun j => P.c (s (posAt P.D j))
  have eq : index G = ∑ x, (P.ecc x : ℚ)/(P.deg x : ℚ) := by
    unfold index
    exact sum_congr rfl fun x _ => by rw [hd.2.1 x, hd.2.2 x]
  rw [eq, cat_total hb hs hcat (fun w v => (w : ℚ) / (v : ℚ))]
  dsimp only
  simp only [Nat.cast_one, div_one]
  have he : (∑ j ∈ range (P.D-1),
      (((max (posAt P.D j) (P.D - posAt P.D j) : ℕ) : ℚ) / ((2+k j : ℕ) : ℚ) +
        k j • ((max (posAt P.D j) (P.D - posAt P.D j)+1 : ℕ) : ℚ))) =
      ∑ j ∈ range (P.D-1), (weight P.D j / 2 + (k j : ℚ) + gain (k j) * weight P.D j) := by
    refine sum_congr rfl ?_
    intro j hj
    simpa only [div_one] using cat_column (mem_range.mp hj) (k j)
  rw [he, sum_add_distrib, sum_add_distrib, ← path_weight hD]
  unfold extra
  simp only [Nat.cast_sum, div_eq_mul_inv, ← sum_mul]
  unfold k
  ring

theorem cat_data {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Profile V}
    {s : ℕ → V} {c : ℕ} (hc : 2 ≤ c) (hf : P.Fits (c+2))
    (hs : P.Shape s) (hcat : Caterpillar P) (hd : DataOf G P) :
    let K := Fintype.card V - (P.D+1)
    let k := fun j => P.c (s (posAt P.D j))
    2 ≤ P.D ∧ Fintype.card V = P.D+K+1 ∧ Admissible P.D c K k ∧
      index G = pathScore P.D + (K : ℚ) + extra P.D k := by
  obtain ⟨_, hb, hdeg, x, hx⟩ := hf
  have hcx : 0 < P.c x := by
    unfold Profile.deg at hx
    split_ifs at hx <;> omega
  obtain ⟨ht, hi, hi'⟩ := cat_parent hb hs hcat hcx
  have hD : 2 ≤ P.D := by omega
  have hcount := cat_total hb hs hcat (fun _ _ => (1 : ℕ))
  simp only [sum_add_distrib, sum_const, card_univ, card_range, nsmul_eq_mul, Nat.cast_id, mul_one] at hcount
  let k := fun j => P.c (s (posAt P.D j))
  have hK : ∑ j ∈ range (P.D-1), k j = Fintype.card V - (P.D+1) := by
    unfold k
    omega
  refine ⟨hD, by omega, ⟨?_, hK, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨hl, hr, _⟩ := posAt_spec (mem_range.mp hj)
    have h := hdeg (s (posAt P.D j))
    simp only [Profile.deg, (hs.base _ hr.le).1, (hs.base _ hr.le).2, hl, hr,
      and_self, ite_true] at h
    dsimp only
    omega
  · obtain ⟨hr, hp⟩ := rankAt_spec hi hi'
    refine ⟨rankAt P.D (P.i x), mem_range.mpr hr, ?_⟩
    dsimp only
    rw [hp, ← hs.unique x ht]
    simp only [Profile.deg, ht, hi, hi', and_self, ite_true] at hx
    omega
  · rw [← hK]
    exact cat_score hb hs hcat hd hD

end InverseIndex
end

section
namespace InverseIndex
open TreeIndex Finset

variable {V : Type*} {D : ℕ} {a : ℕ → ℕ}

/-- In each column, none labels the spine vertex and some labels a leaf. -/
private abbrev CatLabels (D : ℕ) (a : ℕ → ℕ) :=
  Σ i : Fin (D+1), Option (Fin (a i.val))

private def leafDepth (x : CatLabels D a) : ℕ := x.2.elim 0 (fun _ => 1)
private def leafCount (x : CatLabels D a) : ℕ := x.2.elim (a x.1.val) (fun _ => 0)

@[simp] private theorem depth_none (i : Fin (D+1)) :
    leafDepth (a := a) ⟨i,none⟩ = 0 := rfl
@[simp] private theorem depth_some (i : Fin (D+1)) (l : Fin (a i.val)) :
    leafDepth (a := a) ⟨i,some l⟩ = 1 := rfl
@[simp] private theorem count_none (i : Fin (D+1)) :
    leafCount (a := a) ⟨i,none⟩ = a i.val := rfl
@[simp] private theorem count_some (i : Fin (D+1)) (l : Fin (a i.val)) :
    leafCount (a := a) ⟨i,some l⟩ = 0 := rfl

private def catProfile (e : CatLabels D a ≃ V) : Profile V where
  D := D
  i x := (e.symm x).1.val
  t x := leafDepth (e.symm x)
  c x := leafCount (e.symm x)

private def catSpine (e : CatLabels D a ≃ V) (i : ℕ) : V :=
  if h : i ≤ D then e ⟨⟨i, Nat.lt_succ_of_le h⟩, none⟩
  else e ⟨⟨0, Nat.zero_lt_succ D⟩, none⟩

private theorem cat_balanced [Fintype V] (e : CatLabels D a ≃ V) :
    (catProfile e).Balanced := by
  intro j t
  unfold Profile.cell
  rw [card_eq_sum_ones, sum_filter, sum_filter]
  conv_lhs => rw [← e.sum_comp, Fintype.sum_sigma]
  conv_rhs => rw [← e.sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option, Fintype.sum_option]
  by_cases h : i.val = j
  · subst j
    cases t <;> simp [catProfile]
  · simp [catProfile, h]

private theorem cat_shape (e : CatLabels D a ≃ V) (hD : 0 < D)
    (ha : ∀ i, 0 < a i → 0 < i ∧ i < D) :
    (catProfile e).Shape (catSpine e) := by
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro i hi
    change i ≤ D at hi
    simp [catSpine, hi, catProfile]
  · intro x hx
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
    cases u with
    | none =>
      have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
      have hit : (catProfile e).i (e ⟨i,none⟩) = i.val := by simp [catProfile]
      rw [hit]
      unfold catSpine
      split
      · rfl
      · contradiction
    | some l => simp [catProfile] at hx
  · intro x
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
    cases u with
    | none =>
      have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
      simp [catProfile, hi]
    | some l =>
      obtain ⟨hl,hr⟩ := ha i.val (Nat.zero_lt_of_lt l.isLt)
      simp only [catProfile, Equiv.symm_apply_apply, depth_some]
      omega

private theorem cat_card (D : ℕ) (a : ℕ → ℕ) :
    Fintype.card (CatLabels D a) = (∑ i ∈ range (D+1), a i) + (D+1) := by
  unfold CatLabels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_option, Fintype.card_fin, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range a]
  simp

/-- Realize an admissible list of leaf multiplicities on the given vertex type. -/
theorem build_cat {V : Type*} [Fintype V] {D c K : ℕ}
    (hcard : Fintype.card V = D+K+1) (hD : 2 ≤ D) (hc : 2 ≤ c)
    {k : ℕ → ℕ} (hk : Admissible D c K k) :
    ∃ (P : Profile V) (s : ℕ → V), P.Fits (c+2) ∧ P.Shape s ∧ Caterpillar P ∧
      P.D = D ∧ ∀ j ∈ range (D-1), P.c (s (posAt D j)) = k j := by
  let a : ℕ → ℕ := fun i => if 0 < i ∧ i < D then k (rankAt D i) else 0
  have ha (i : ℕ) (hi : 0 < a i) : 0 < i ∧ i < D := by
    by_contra h
    simp [a,h] at hi
  have hac (i : ℕ) : a i ≤ c := by
    unfold a
    split
    · next h => exact hk.1 _ (mem_range.mpr (rankAt_spec h.1 h.2).1)
    · exact le_trans (Nat.zero_le 2) hc
  have hap (j : ℕ) (hj : j ∈ range (D-1)) : a (posAt D j) = k j := by
    obtain ⟨hl,hr,he,_⟩ := posAt_spec (mem_range.mp hj)
    simp [a, hl, hr, he]
  have hd : 0 < D := by omega
  have ha_sum : (∑ i ∈ range (D+1), a i) = K := by
    rw [sum_path hd, sum_congr rfl hap, hk.2.1]
    simp [a]
  have he : Fintype.card (CatLabels D a) = Fintype.card V := by
    rw [cat_card, ha_sum, hcard]
    omega
  let e := Fintype.equivOfCardEq he
  have hs := cat_shape e hd ha
  have hp (j : ℕ) (hj : j ∈ range (D-1)) :
      (catProfile e).c (catSpine e (posAt D j)) = k j := by
    have hi := (posAt_spec (mem_range.mp hj)).2.1.le
    simp [catProfile, catSpine, hi, hap j hj]
  refine ⟨catProfile e, catSpine e, ⟨⟨_,hs⟩, cat_balanced e, ?_, ?_⟩, hs, ?_, rfl, hp⟩
  · intro x
    have hx : (catProfile e).c x ≤ c := by
      obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
      cases u <;> simp [catProfile, hac]
    unfold Profile.deg
    split <;> omega
  · obtain ⟨j,hj,hfull⟩ := hk.2.2
    obtain ⟨hl,hr,_⟩ := posAt_spec (mem_range.mp hj)
    obtain ⟨hi,ht⟩ := hs.base (posAt D j) hr.le
    refine ⟨catSpine e (posAt D j), ?_⟩
    rw [Profile.deg, hi, ht, hp j hj, hfull]
    have hright : posAt D j < (catProfile e).D := hr
    simp [hl, hright, Nat.add_comm]
  · intro x
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
    cases u <;> simp [catProfile]

end InverseIndex
end
