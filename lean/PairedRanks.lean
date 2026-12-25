import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs

/-!
# OP-4471, Step 5: the alternating-cycle mismatch obstruction

Goods are natural numbers below `m`, a ranking is a map from positions to goods, and its pairs sit
at positions `2 * i`, `2 * i + 1`.  A colouring `c : ℕ → Bool` is *valid* for a ranking when it
splits every pair.  Fix `ℓ = 2 * k` with `k ≥ 2`.  The first ranking is the identity.  The two
second rankings `rankP k` and `rankQ k` both cut the two alternating `ℓ`-cycles on the blocks
`[0, ℓ)` and `[ℓ, 2ℓ)` and reconnect the resulting paths, in the two possible ways.

`cycle_mismatch` shows that a colouring valid for the first profile and a colouring valid for the
second profile differ on at least `ℓ` goods: each of them alternates on both blocks, and the two
reconnections force opposite relative phases of the blocks.  `some_step_costly` is the resulting
three-step statement: along any chain of three changes joining such colourings, one change moves at
least `ℓ / 3` goods.
-/

namespace PairedRanks

/-- A colouring splits every pair of the ranking `π` among the first `m` positions. -/
def Splits (m : ℕ) (π : ℕ → ℕ) (c : ℕ → Bool) : Prop :=
  ∀ i, 2 * i + 1 < m → c (π (2 * i)) ≠ c (π (2 * i + 1))

/-- Number of goods below `m` whose owner differs. -/
def ham (m : ℕ) (c c' : ℕ → Bool) : ℕ :=
  ((Finset.range m).filter (fun g => c g ≠ c' g)).card

/-- Second ranking of the profile `P′`: cross pairs `{ℓ - 1, ℓ + 1}` and `{0, ℓ + 2}`. -/
def rankP (k j : ℕ) : ℕ :=
  if j + 1 < 2 * k then j + 1
  else if j + 1 = 2 * k then 2 * k + 1
  else if j = 2 * k then 0
  else if j + 1 < 4 * k then j + 1
  else if j + 1 = 4 * k then 2 * k
  else j

/-- Second ranking of the profile `P″`: cross pairs `{ℓ - 1, ℓ + 2}` and `{0, ℓ + 1}`. -/
def rankQ (k j : ℕ) : ℕ :=
  if j + 1 < 2 * k then j + 1
  else if j + 1 = 2 * k then 2 * k + 2
  else if j = 2 * k then 0
  else if j = 2 * k + 1 then 2 * k + 1
  else if j + 1 < 4 * k then j + 1
  else if j + 1 = 4 * k then 2 * k
  else j

/-! ### The two rankings are genuine rankings of the first `m` goods -/

theorem rankP_injective (k : ℕ) (hk : 2 ≤ k) (i j : ℕ) (h : rankP k i = rankP k j) : i = j := by
  unfold rankP at h
  split_ifs at h <;> omega

theorem rankQ_injective (k : ℕ) (hk : 2 ≤ k) (i j : ℕ) (h : rankQ k i = rankQ k j) : i = j := by
  unfold rankQ at h
  split_ifs at h <;> omega

theorem rankP_lt (k m : ℕ) (hm : 4 * k ≤ m) (j : ℕ) (hj : j < m) : rankP k j < m := by
  unfold rankP
  split_ifs <;> omega

theorem rankQ_lt (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (j : ℕ) (hj : j < m) :
    rankQ k j < m := by
  unfold rankQ
  split_ifs <;> omega

/-! ### Evaluating the rankings -/

theorem rankP_low (k j : ℕ) (h : j + 1 < 2 * k) : rankP k j = j + 1 := by
  rw [rankP, ite_eq_left h]

theorem rankP_mid (k j : ℕ) (h : j = 2 * k) : rankP k j = 0 := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  rw [rankP, ite_eq_right h1, ite_eq_right h2, ite_eq_left h]

theorem rankP_tail (k j : ℕ) (h : 2 * k < j) (h' : j + 1 < 4 * k) : rankP k j = j + 1 := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  have h3 : ¬ (j = 2 * k) := by omega
  rw [rankP, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h']

theorem rankP_last (k j : ℕ) (h : j + 1 = 4 * k) : rankP k j = 2 * k := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  have h3 : ¬ (j = 2 * k) := by omega
  have h4 : ¬ (j + 1 < 4 * k) := by omega
  rw [rankP, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h]

theorem rankQ_low (k j : ℕ) (h : j + 1 < 2 * k) : rankQ k j = j + 1 := by
  rw [rankQ, ite_eq_left h]

theorem rankQ_mid (k j : ℕ) (h : j = 2 * k) : rankQ k j = 0 := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  rw [rankQ, ite_eq_right h1, ite_eq_right h2, ite_eq_left h]

theorem rankQ_next (k j : ℕ) (h : j = 2 * k + 1) : rankQ k j = 2 * k + 1 := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  have h3 : ¬ (j = 2 * k) := by omega
  rw [rankQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h]

theorem rankQ_tail (k j : ℕ) (h : 2 * k + 1 < j) (h' : j + 1 < 4 * k) : rankQ k j = j + 1 := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  have h3 : ¬ (j = 2 * k) := by omega
  have h4 : ¬ (j = 2 * k + 1) := by omega
  rw [rankQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h']

theorem rankQ_last (k j : ℕ) (h : j + 1 = 4 * k) (hk : 2 ≤ k) : rankQ k j = 2 * k := by
  have h1 : ¬ (j + 1 < 2 * k) := by omega
  have h2 : ¬ (j + 1 = 2 * k) := by omega
  have h3 : ¬ (j = 2 * k) := by omega
  have h4 : ¬ (j = 2 * k + 1) := by omega
  have h5 : ¬ (j + 1 < 4 * k) := by omega
  rw [rankQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h]

/-! ### Two-colour bookkeeping -/

theorem bool_back : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide

theorem bool_close : ∀ x y z w : Bool, x ≠ y → z ≠ x → w ≠ z → y ≠ w := by decide

theorem bool_shift : ∀ p q p' q' : Bool, p ≠ q → p' ≠ q' → q ≠ q' → p ≠ p' := by decide

theorem bool_opposite : ∀ a y w b : Bool, a ≠ y → y ≠ w → w ≠ b → b ≠ a := by decide

theorem bool_same : ∀ a v b : Bool, a ≠ v → v ≠ b → b = a := by decide

/-! ### Alternation along a path -/

/-- Along an alternating path, goods at even distance have the same colour. -/
theorem alt_even (c : ℕ → Bool) (a n : ℕ)
    (h : ∀ g, a ≤ g → g + 1 < a + n → c (g + 1) ≠ c g) :
    ∀ i, 2 * i < n → c (a + 2 * i) = c a := by
  intro i
  induction i with
  | zero =>
    intro _
    have e : a + 2 * 0 = a := by omega
    rw [e]
  | succ i ih =>
    intro hi
    have h1 := h (a + 2 * i) (by omega) (by omega)
    have h2 := h (a + 2 * i + 1) (by omega) (by omega)
    have e : a + 2 * (i + 1) = a + 2 * i + 1 + 1 := by omega
    rw [e]
    exact (bool_back _ _ _ h2 h1).trans (ih (by omega))

/-- Along an alternating path, goods at odd distance have opposite colours. -/
theorem alt_odd (c : ℕ → Bool) (a n : ℕ)
    (h : ∀ g, a ≤ g → g + 1 < a + n → c (g + 1) ≠ c g) :
    ∀ i, 2 * i + 1 < n → c (a + 2 * i + 1) ≠ c a := by
  intro i hi
  have h1 := h (a + 2 * i) (by omega) (by omega)
  have h0 := alt_even c a n h i (by omega)
  rw [h0] at h1
  exact h1

/-- Two colourings alternating along the same path differ everywhere on it once they differ at
its first good. -/
theorem diff_block (c c' : ℕ → Bool) (a n : ℕ)
    (h : ∀ g, a ≤ g → g + 1 < a + n → c (g + 1) ≠ c g)
    (h' : ∀ g, a ≤ g → g + 1 < a + n → c' (g + 1) ≠ c' g)
    (h0 : c a ≠ c' a) :
    ∀ i, i < n → c (a + i) ≠ c' (a + i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact h0
  | succ i ih =>
    intro hi
    have e1 := h (a + i) (by omega) (by omega)
    have e2 := h' (a + i) (by omega) (by omega)
    have e0 := ih (by omega)
    have e : a + (i + 1) = a + i + 1 := by omega
    rw [e]
    exact bool_shift _ _ _ _ e1 e2 e0

/-- A block of `n` goods on which two colourings disagree everywhere costs at least `n`. -/
theorem card_of_block (m a n : ℕ) (hm : a + n ≤ m) (c c' : ℕ → Bool)
    (h : ∀ i, i < n → c (a + i) ≠ c' (a + i)) : n ≤ ham m c c' := by
  unfold ham
  have hsub : (Finset.range n).image (fun i => a + i) ⊆
      (Finset.range m).filter (fun g => c g ≠ c' g) := by
    intro g hg
    obtain ⟨i, hi, hig⟩ := Finset.mem_image.mp hg
    have hi' : i < n := Finset.mem_range.mp hi
    have hgm : g < m := by omega
    have hne : c g ≠ c' g := by
      rw [← hig]
      exact h i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgm, hne⟩
  have hcard : ((Finset.range n).image (fun i => a + i)).card = n := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.add_left_cancel hxy),
      Finset.card_range]
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

/-- The number of changed owners satisfies the triangle inequality. -/
theorem ham_triangle (m : ℕ) (a b c : ℕ → Bool) : ham m a c ≤ ham m a b + ham m b c := by
  unfold ham
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro g hg
  have hg' := Finset.mem_filter.mp hg
  by_cases hab : a g = b g
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg'.1, ?_⟩)
    intro hbc
    exact hg'.2 (hab.trans hbc)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg'.1, hab⟩)

/-! ### The second block is still an alternating cycle minus one edge -/

/-- The path `ℓ + 2, …, 2ℓ - 1, ℓ, ℓ + 1` has an odd number of edges, so its two ends have
opposite colours and the whole block `[ℓ, 2ℓ)` alternates. -/
theorem tail_closes (k : ℕ) (hk : 2 ≤ k) (c : ℕ → Bool)
    (hT : ∀ g, 2 * k + 2 ≤ g → g + 1 < 4 * k → c (g + 1) ≠ c g)
    (hW : c (2 * k) ≠ c (4 * k - 1))
    (hF : c (2 * k + 1) ≠ c (2 * k)) :
    ∀ g, 2 * k ≤ g → g + 1 < 2 * k + 2 * k → c (g + 1) ≠ c g := by
  have hodd := alt_odd c (2 * k + 2) (2 * k - 2)
    (fun g hg hg' => hT g hg (by omega)) (k - 2) (by omega)
  have e : 2 * k + 2 + 2 * (k - 2) + 1 = 4 * k - 1 := by omega
  rw [e] at hodd
  have hmid : c (2 * k + 2) ≠ c (2 * k + 1) := bool_close _ _ _ _ hodd hW hF
  intro g hg hg'
  have hcase : g = 2 * k ∨ g = 2 * k + 1 ∨ 2 * k + 2 ≤ g := by omega
  rcases hcase with h | h | h
  · rw [h]
    exact hF
  · have e2 : g + 1 = 2 * k + 2 := by omega
    rw [e2, h]
    exact hmid
  · exact hT g h (by omega)

/-- Colourings valid for `P′` alternate on both blocks, with opposite phases. -/
theorem edgesP (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (c : ℕ → Bool)
    (h1 : Splits m (fun j => j) c) (h2 : Splits m (rankP k) c) :
    (∀ g, g + 1 < 2 * k → c (g + 1) ≠ c g) ∧
    (∀ g, 2 * k ≤ g → g + 1 < 2 * k + 2 * k → c (g + 1) ≠ c g) ∧
    c (2 * k) ≠ c 0 := by
  have hid : ∀ i, 2 * i + 1 < 4 * k → c (2 * i + 1) ≠ c (2 * i) := by
    intro i hi
    have e : c (2 * i) ≠ c (2 * i + 1) := h1 i (by omega)
    exact e.symm
  have hB0 : ∀ g, g + 1 < 2 * k → c (g + 1) ≠ c g := by
    intro g hg
    obtain ⟨i, hi | hi⟩ : ∃ i, g = 2 * i ∨ g = 2 * i + 1 := ⟨g / 2, by omega⟩
    · rw [hi]
      exact hid i (by omega)
    · have e : c (rankP k (2 * i)) ≠ c (rankP k (2 * i + 1)) := h2 i (by omega)
      rw [rankP_low k (2 * i) (by omega), rankP_low k (2 * i + 1) (by omega)] at e
      rw [hi]
      exact e.symm
  have hT : ∀ g, 2 * k + 2 ≤ g → g + 1 < 4 * k → c (g + 1) ≠ c g := by
    intro g hg hg'
    obtain ⟨i, hi | hi⟩ : ∃ i, g = 2 * i ∨ g = 2 * i + 1 := ⟨g / 2, by omega⟩
    · rw [hi]
      exact hid i (by omega)
    · have e : c (rankP k (2 * i)) ≠ c (rankP k (2 * i + 1)) := h2 i (by omega)
      rw [rankP_tail k (2 * i) (by omega) (by omega),
        rankP_tail k (2 * i + 1) (by omega) (by omega)] at e
      rw [hi]
      exact e.symm
  have hW : c (2 * k) ≠ c (4 * k - 1) := by
    have e : c (rankP k (2 * (2 * k - 1))) ≠ c (rankP k (2 * (2 * k - 1) + 1)) :=
      h2 (2 * k - 1) (by omega)
    rw [rankP_tail k (2 * (2 * k - 1)) (by omega) (by omega),
      rankP_last k (2 * (2 * k - 1) + 1) (by omega)] at e
    have e4 : 2 * (2 * k - 1) + 1 = 4 * k - 1 := by omega
    rw [e4] at e
    exact e.symm
  have hF : c (2 * k + 1) ≠ c (2 * k) := hid k (by omega)
  have hB1 := tail_closes k hk c hT hW hF
  have hX : c 0 ≠ c (2 * k + 1 + 1) := by
    have e : c (rankP k (2 * k)) ≠ c (rankP k (2 * k + 1)) := h2 k (by omega)
    rw [rankP_mid k (2 * k) rfl, rankP_tail k (2 * k + 1) (by omega) (by omega)] at e
    exact e
  have hY : c (2 * k + 1 + 1) ≠ c (2 * k + 1) := hB1 (2 * k + 1) (by omega) (by omega)
  exact ⟨hB0, hB1, bool_opposite _ _ _ _ hX hY hF⟩

/-- Colourings valid for `P″` alternate on both blocks, with equal phases. -/
theorem edgesQ (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (c : ℕ → Bool)
    (h1 : Splits m (fun j => j) c) (h2 : Splits m (rankQ k) c) :
    (∀ g, g + 1 < 2 * k → c (g + 1) ≠ c g) ∧
    (∀ g, 2 * k ≤ g → g + 1 < 2 * k + 2 * k → c (g + 1) ≠ c g) ∧
    c (2 * k) = c 0 := by
  have hid : ∀ i, 2 * i + 1 < 4 * k → c (2 * i + 1) ≠ c (2 * i) := by
    intro i hi
    have e : c (2 * i) ≠ c (2 * i + 1) := h1 i (by omega)
    exact e.symm
  have hB0 : ∀ g, g + 1 < 2 * k → c (g + 1) ≠ c g := by
    intro g hg
    obtain ⟨i, hi | hi⟩ : ∃ i, g = 2 * i ∨ g = 2 * i + 1 := ⟨g / 2, by omega⟩
    · rw [hi]
      exact hid i (by omega)
    · have e : c (rankQ k (2 * i)) ≠ c (rankQ k (2 * i + 1)) := h2 i (by omega)
      rw [rankQ_low k (2 * i) (by omega), rankQ_low k (2 * i + 1) (by omega)] at e
      rw [hi]
      exact e.symm
  have hT : ∀ g, 2 * k + 2 ≤ g → g + 1 < 4 * k → c (g + 1) ≠ c g := by
    intro g hg hg'
    obtain ⟨i, hi | hi⟩ : ∃ i, g = 2 * i ∨ g = 2 * i + 1 := ⟨g / 2, by omega⟩
    · rw [hi]
      exact hid i (by omega)
    · have e : c (rankQ k (2 * i)) ≠ c (rankQ k (2 * i + 1)) := h2 i (by omega)
      rw [rankQ_tail k (2 * i) (by omega) (by omega),
        rankQ_tail k (2 * i + 1) (by omega) (by omega)] at e
      rw [hi]
      exact e.symm
  have hW : c (2 * k) ≠ c (4 * k - 1) := by
    have e : c (rankQ k (2 * (2 * k - 1))) ≠ c (rankQ k (2 * (2 * k - 1) + 1)) :=
      h2 (2 * k - 1) (by omega)
    rw [rankQ_tail k (2 * (2 * k - 1)) (by omega) (by omega),
      rankQ_last k (2 * (2 * k - 1) + 1) (by omega) hk] at e
    have e4 : 2 * (2 * k - 1) + 1 = 4 * k - 1 := by omega
    rw [e4] at e
    exact e.symm
  have hF : c (2 * k + 1) ≠ c (2 * k) := hid k (by omega)
  have hB1 := tail_closes k hk c hT hW hF
  have hX : c 0 ≠ c (2 * k + 1) := by
    have e : c (rankQ k (2 * k)) ≠ c (rankQ k (2 * k + 1)) := h2 k (by omega)
    rw [rankQ_mid k (2 * k) rfl, rankQ_next k (2 * k + 1) rfl] at e
    exact e
  exact ⟨hB0, hB1, bool_same _ _ _ hX hF⟩

/-! ### The obstruction -/

/-- **Alternating-cycle mismatch.**  With `ℓ = 2 * k ≥ 4` and at least `2ℓ` goods, a colouring
splitting all pairs of the identity ranking and of `rankP k`, and a colouring splitting all pairs
of the identity ranking and of `rankQ k`, differ on at least `ℓ` goods. -/
theorem cycle_mismatch (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (c c' : ℕ → Bool)
    (h1 : Splits m (fun j => j) c) (h2 : Splits m (rankP k) c)
    (h1' : Splits m (fun j => j) c') (h2' : Splits m (rankQ k) c') :
    2 * k ≤ ham m c c' := by
  obtain ⟨a0, a1, aph⟩ := edgesP k m hk hm c h1 h2
  obtain ⟨b0, b1, bph⟩ := edgesQ k m hk hm c' h1' h2'
  by_cases h0 : c 0 = c' 0
  · have hd : c (2 * k) ≠ c' (2 * k) := by
      rw [bph, ← h0]
      exact aph
    exact card_of_block m (2 * k) (2 * k) (by omega) c c'
      (diff_block c c' (2 * k) (2 * k) a1 b1 hd)
  · exact card_of_block m 0 (2 * k) (by omega) c c'
      (diff_block c c' 0 (2 * k) (fun g _ hg => a0 g (by omega))
        (fun g _ hg => b0 g (by omega)) h0)

/-- Three changes joining a `P′`-valid colouring to a `P″`-valid colouring move at least `ℓ`
goods in total. -/
theorem three_steps (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (x0 x1 x2 x3 : ℕ → Bool)
    (h1 : Splits m (fun j => j) x0) (h2 : Splits m (rankP k) x0)
    (h1' : Splits m (fun j => j) x3) (h2' : Splits m (rankQ k) x3) :
    2 * k ≤ ham m x0 x1 + ham m x1 x2 + ham m x2 x3 := by
  have h := cycle_mismatch k m hk hm x0 x3 h1 h2 h1' h2'
  have t1 := ham_triangle m x0 x2 x3
  have t2 := ham_triangle m x0 x1 x2
  omega

/-- One of the three changes moves at least `ℓ / 3` goods. -/
theorem some_step_costly (k m : ℕ) (hk : 2 ≤ k) (hm : 4 * k ≤ m) (x0 x1 x2 x3 : ℕ → Bool)
    (h1 : Splits m (fun j => j) x0) (h2 : Splits m (rankP k) x0)
    (h1' : Splits m (fun j => j) x3) (h2' : Splits m (rankQ k) x3) :
    2 * k ≤ 3 * ham m x0 x1 ∨ 2 * k ≤ 3 * ham m x1 x2 ∨ 2 * k ≤ 3 * ham m x2 x3 := by
  have h := three_steps k m hk hm x0 x1 x2 x3 h1 h2 h1' h2'
  omega

end PairedRanks

#print axioms PairedRanks.Splits
#print axioms PairedRanks.ham
#print axioms PairedRanks.rankP
#print axioms PairedRanks.rankQ
#print axioms PairedRanks.rankP_injective
#print axioms PairedRanks.rankQ_injective
#print axioms PairedRanks.rankP_lt
#print axioms PairedRanks.rankQ_lt
#print axioms PairedRanks.rankP_low
#print axioms PairedRanks.rankP_mid
#print axioms PairedRanks.rankP_tail
#print axioms PairedRanks.rankP_last
#print axioms PairedRanks.rankQ_low
#print axioms PairedRanks.rankQ_mid
#print axioms PairedRanks.rankQ_next
#print axioms PairedRanks.rankQ_tail
#print axioms PairedRanks.rankQ_last
#print axioms PairedRanks.bool_back
#print axioms PairedRanks.bool_close
#print axioms PairedRanks.bool_shift
#print axioms PairedRanks.bool_opposite
#print axioms PairedRanks.bool_same
#print axioms PairedRanks.alt_even
#print axioms PairedRanks.alt_odd
#print axioms PairedRanks.diff_block
#print axioms PairedRanks.card_of_block
#print axioms PairedRanks.ham_triangle
#print axioms PairedRanks.tail_closes
#print axioms PairedRanks.edgesP
#print axioms PairedRanks.edgesQ
#print axioms PairedRanks.cycle_mismatch
#print axioms PairedRanks.three_steps
#print axioms PairedRanks.some_step_costly
