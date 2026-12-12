import AverageModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sigma

/-! Completion of partially filled transport plans. -/
noncomputable section
namespace Transport.Average
open Finset

variable {A B : Type}

/-- Consecutive intervals of specified lengths, with a telescoping identity
that avoids choosing an order on the underlying type. -/
private theorem partition_exists (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset A) :
    ∃ l : A → ℝ,
      (∀ i ∈ s, 0 ≤ l i ∧ l i + f i ≤ ∑ k ∈ s, f k) ∧
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k → l i + f i ≤ l k ∨ l k + f k ≤ l i) ∧
      ∀ g : ℝ → ℝ, ∑ i ∈ s, (g (l i + f i) - g (l i)) = g (∑ i ∈ s, f i) - g 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l, hb, hd, ht⟩ := ih
    let L := fun i => if i = a then ∑ k ∈ s, f k else l i
    have e : ∀ i ∈ s, L i = l i := fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi ha)
    have ea : L a = ∑ k ∈ s, f k := ite_eq_left rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · intro i hi
      rw [sum_insert ha]
      rcases mem_insert.mp hi with rfl | hi
      · rw [ea, add_comm]
        exact ⟨sum_nonneg fun k _ => hf k, le_rfl⟩
      · rw [e i hi]
        exact ⟨(hb i hi).1, (hb i hi).2.trans (le_add_of_nonneg_left (hf _))⟩
    · intro i hi₀ k hk₀ h
      rcases mem_insert.mp hi₀ with rfl | hi <;> rcases mem_insert.mp hk₀ with rfl | hk
      · exact (h rfl).elim
      · rw [ea, e k hk]
        exact Or.inr (hb k hk).2
      · rw [ea, e i hi]
        exact Or.inl (hb i hi).2
      · rw [e i hi, e k hk]
        exact hd i hi k hk h
    · intro g
      rw [sum_insert ha, sum_insert ha, ea, add_comm (f a)]
      have he : ∑ i ∈ s, (g (L i + f i) - g (L i)) = g (∑ i ∈ s, f i) - g 0 := by
        refine Eq.trans (sum_congr rfl ?_) (ht g)
        intro i hi
        rw [e i hi]
      rw [he]
      ring

private def overlap (a b c d : ℝ) : ℝ :=
  (min b d - min a d) - (min b c - min a c)

private lemma overlap_comm (a b c d : ℝ) : overlap a b c d = overlap c d a b := by
  unfold overlap
  rw [min_comm b d, min_comm a d, min_comm b c, min_comm a c]
  ring

private lemma overlap_nonneg {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    0 ≤ overlap a b c d := by
  unfold overlap
  apply sub_nonneg.mpr
  rcases le_total c a with h | h
  · rw [min_eq_right (h.trans hab), min_eq_right h, sub_self]
    exact sub_nonneg.mpr (min_le_min_right d hab)
  · rw [min_eq_left h, min_eq_left (h.trans hcd)]
    exact sub_le_sub (min_le_min le_rfl hcd) le_rfl

private lemma overlap_lt {a b c d : ℝ} (hab : a ≤ b) (h : 0 < overlap a b c d) : c < b := by
  by_contra! hn
  unfold overlap at h
  have h1 := min_le_left b d
  rcases le_total a d with had | had
  · rw [min_eq_left had, min_eq_left hn, min_eq_left (hab.trans hn)] at h
    exact (not_lt_of_ge (sub_le_sub h1 le_rfl)) (sub_pos.mp h)
  · rw [min_eq_right had, min_eq_right (had.trans hab), min_eq_left hn,
      min_eq_left (hab.trans hn), sub_self] at h
    exact (not_lt_of_ge (sub_nonneg.mpr hab)) (sub_pos.mp h)

variable [Fintype A] [Fintype B]

private lemma overlap_sum (f : A → ℝ) (l : A → ℝ)
    (ht : ∀ g : ℝ → ℝ, ∑ i, (g (l i + f i) - g (l i)) = g (∑ i, f i) - g 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ∑ i, f i) :
    ∑ i, overlap a b (l i) (l i + f i) = b - a := by
  unfold overlap
  rw [ht (fun x => min b x - min a x)]
  rw [min_eq_left hb, min_eq_left (hab.trans hb), min_eq_right ha,
    min_eq_right (ha.trans hab), sub_self, sub_zero]

/-- A rectangle-free plan exists for arbitrary nonnegative balanced finite marginals. -/
theorem free_transport (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (he : ∑ i, r i = ∑ j, s j) :
    ∃ q : A → B → ℝ, (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = r i) ∧
      (∀ j, ∑ i, q i j = s j) ∧ Free q := by
  obtain ⟨l, hl, dl, tl⟩ := partition_exists r hr univ
  obtain ⟨k, hk, dk, tk⟩ := partition_exists s hs univ
  simp only [mem_univ, forall_const] at hl dl hk dk
  let q := fun i j => overlap (l i) (l i + r i) (k j) (k j + s j)
  have rl (i) := le_add_of_nonneg_right (a := l i) (hr i)
  have sk (j) := le_add_of_nonneg_right (a := k j) (hs j)
  refine ⟨q, fun i j => overlap_nonneg (rl i) (sk j), ?_, ?_, ?_⟩
  · intro i
    have ht := (hl i).2
    rw [he] at ht
    exact (overlap_sum s k tk (hl i).1 (rl i) ht).trans (add_sub_cancel_left _ _)
  · intro j
    have ht := (hk j).2
    rw [← he] at ht
    simp only [q, overlap_comm (l _) (l _ + r _) (k j) (k j + s j)]
    exact (overlap_sum r l tl (hk j).1 (sk j) ht).trans (add_sub_cancel_left _ _)
  · have noCross (i i' : A) (j j' : B) (hi : l i + r i ≤ l i')
        (hj : k j + s j ≤ k j') (h : 0 < q i j') (h' : 0 < q i' j) : False := by
      have hx : k j' < l i + r i := overlap_lt (rl i) h
      have hy : l i' < k j + s j := overlap_lt (sk j) (by rwa [overlap_comm])
      exact (not_lt_of_ge hj) ((hx.trans_le hi).trans hy)
    intro i i' j j' hii hjj h₁ h₂ h₃ h₄
    rcases dl i i' hii with hi | hi <;> rcases dk j j' hjj with hj | hj
    · exact noCross i i' j j' hi hj h₃ h₄
    · exact noCross i i' j' j hi hj h₁ h₂
    · exact noCross i' i j j' hi hj h₂ h₁
    · exact noCross i' i j' j hi hj h₄ h₃

variable {X Y : Type} [Fintype X] [Fintype Y]

private def patch (p : A → B → ℝ) (u : A → Y → ℝ) (v : X → Y → ℝ) :
    (A ⊕ X) → (B ⊕ Y) → ℝ
  | .inl i, .inl j => p i j
  | .inl i, .inr y => u i y
  | .inr _, .inl _ => 0
  | .inr x, .inr y => v x y

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Y] in
private lemma patch_free {p : A → B → ℝ} {u : A → Y → ℝ} {v : X → Y → ℝ}
    (hp : Free p) (hv : Free v)
    (hu : ∀ i k y, 0 < u i y → 0 < u k y → i = k)
    (hc : ∀ i x y z, 0 < u i y → 0 < v x y → 0 < u i z → 0 < v x z → y = z) :
    Free (patch p u v) := by
  intro i k j l hik hjl h₁ h₂ h₃ h₄
  cases i <;> cases k <;> cases j <;> cases l <;>
    simp only [patch, lt_self_iff_false, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at *
  all_goals first
    | exact hp _ _ _ _ hik hjl h₁ h₂ h₃ h₄
    | exact hv _ _ _ _ hik hjl h₁ h₂ h₃ h₄
    | exact hik (hu _ _ _ h₁ h₄)
    | exact hik (hu _ _ _ h₃ h₂)
    | exact hjl (hc _ _ _ _ h₁ h₄ h₃ h₂)
    | exact hjl (hc _ _ _ _ h₄ h₁ h₂ h₃)

private theorem patch_bound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {p : A → B → ℝ} {u : A → Y → ℝ} {v : X → Y → ℝ}
    (ha : Fintype.card A + Fintype.card X = m)
    (hb : Fintype.card B + Fintype.card Y = n)
    (hp : Margins (patch p u v)) (hf : Free (patch p u v)) :
    edges p ≤ Fintype.card B + D m n := by
  have h := le_D hm hmn (by rw [Fintype.card_sum, ha]) (by rw [Fintype.card_sum, hb]) hp hf
  have h₁ : edges p + Fintype.card Y ≤ edges (patch p u v) := by
    unfold edges
    rw [Fintype.sum_sum_type]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro j _
      simp only [colDegree, card_filter]
      rw [Fintype.sum_sum_type]
      simp only [patch, lt_self_iff_false, ↓reduceIte, sum_const_zero, add_zero]
      exact le_rfl
    · simpa using (sum_le_sum (s := univ) (fun y _ => colDegree_pos hp (.inr y)))
  omega

private theorem finish_patch {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (p : A → B → ℝ) (ha : Fintype.card A ≤ m)
    (hn : ∀ i j, 0 ≤ p i j) (hc : ∀ j, ∑ i, p i j = 1) (hf : Free p)
    (u : A → Y → ℝ) (hb : Fintype.card B + Fintype.card Y = n)
    (hu : ∀ i y, 0 ≤ u i y)
    (hur : ∀ i, ∑ y, u i y = (n:ℝ)/m - ∑ j, p i j)
    (huc : ∀ y, ∑ i, u i y ≤ 1)
    (hpriv : ∀ i k y, 0 < u i y → 0 < u k y → i = k)
    (hpart : ∀ i y z, 0 < u i y → ∑ k, u k y < 1 →
                       0 < u i z → ∑ k, u k z < 1 → y = z) :
    edges p ≤ Fintype.card B + D m n := by
  let X := Fin (m - Fintype.card A)
  let r : X → ℝ := fun _ => (n:ℝ)/m
  let s : Y → ℝ := fun y => 1 - ∑ i, u i y
  have hX : Fintype.card A + Fintype.card X = m := by
    simp only [X, Fintype.card_fin]; omega
  have he : ∑ x, r x = ∑ y, s y := by
    have hX' : (Fintype.card A : ℝ) + Fintype.card X = m := by exact_mod_cast hX
    have hY' : (Fintype.card B : ℝ) + Fintype.card Y = n := by exact_mod_cast hb
    have hmul : (m:ℝ) * ((n:ℝ)/m) = n := mul_div_cancel₀ _ (by positivity)
    simp only [r, s, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [sum_comm]
    simp only [hur, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_comm]
    simp only [hc, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hmul2 := congrArg (fun a : ℝ => a * ((n:ℝ)/m)) hX'
    linarith
  obtain ⟨v,hv,hvr,hvc,hvf⟩ := free_transport r s (fun _ => by unfold r; positivity)
    (fun y => sub_nonneg.mpr (huc y)) he
  have hlt (x : X) (y : Y) (h : 0 < v x y) : ∑ i, u i y < 1 := by
    apply sub_pos.mp
    change 0 < s y
    rw [← hvc]
    exact h.trans_le (single_le_sum (f := fun x => v x y) (fun x _ => hv x y) (mem_univ x))
  refine patch_bound (p := p) (u := u) (v := v) hm hmn hX hb ?_
    (patch_free hf hvf hpriv fun i x y z h₁ h₂ h₃ h₄ =>
      hpart i y z h₁ (hlt x y h₂) h₃ (hlt x z h₄))
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|x) (j|y)
    · exact hn i j
    · exact hu i y
    · exact le_rfl
    · exact hv x y
  · rintro (i|x) <;> rw [Fintype.card_sum, Fintype.card_sum, hb, hX, Fintype.sum_sum_type]
    · simp only [patch, hur, add_sub_cancel]
    · simp only [patch, hvr, sum_const_zero, zero_add, r]
  · rintro (j|y) <;> rw [Fintype.sum_sum_type]
    · simp only [patch, hc, sum_const_zero, add_zero]
    · simp only [patch, hvc, s, add_sub_cancel]

private abbrev Slots (t : A → ℕ) (P : A → Prop) (k : ℕ) :=
  (Σ i, Fin (t i)) ⊕ ({i // P i} ⊕ Fin k)

section
variable [DecidableEq A] (t : A → ℕ) (P : A → Prop) (k : ℕ) (f : A → ℝ)

/-- Allocate full private columns and at most one fractional column to each row. -/
private def reserve (i : A) : Slots t P k → ℝ
  | .inl y => if i = y.1 then 1 else 0
  | .inr (.inl y) => if i = y.val then f y.val else 0
  | .inr (.inr _) => 0

private lemma reserve_row [DecidablePred P] (hf : ∀ i, ¬ P i → f i = 0) (i : A) :
    ∑ y, reserve t P k f i y = (t i : ℝ) + f i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp only [reserve, sum_const_zero, add_zero]
  congr 1
  · rw [sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  · have he := sum_subtype (p := P) (F := inferInstance) (univ.filter P) (by simp)
      (fun a => if i = a then f a else 0)
    rw [← he, sum_ite_eq]
    by_cases hi : P i
    · simp [hi]
    · simp [hi, hf i hi]

omit [Fintype A] in
private lemma reserve_private (i l : A) (y : Slots t P k)
    (hi : 0 < reserve t P k f i y) (hl : 0 < reserve t P k f l y) : i = l := by
  rcases y with y | y | y
  · by_cases h : i = y.1
    · by_cases h' : l = y.1
      · exact h.trans h'.symm
      · simp [reserve, h'] at hl
    · simp [reserve, h] at hi
  · by_cases h : i = y.val
    · by_cases h' : l = y.val
      · exact h.trans h'.symm
      · simp [reserve, h'] at hl
    · simp [reserve, h] at hi
  · simp [reserve] at hi

private lemma reserve_partial [DecidablePred P] (i : A) (y : Slots t P k) (hi : 0 < reserve t P k f i y)
    (hy : ∑ a, reserve t P k f a y < 1) :
    ∃ h : P i, y = .inr (.inl ⟨i,h⟩) := by
  rcases y with y | y | y
  · simp [reserve] at hy
  · by_cases h : i = y.val
    · subst i
      exact ⟨y.property, rfl⟩
    · simp [reserve, h] at hi
  · simp [reserve] at hi
end

/-- Extend a partial plan whose columns already have unit mass. Each underfilled
row may reserve one partial column from the capacity of the unused rows. -/
theorem complete {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {A B : Type} [Fintype A] [Fintype B] (p : A → B → ℝ)
    (ha : Fintype.card A ≤ m) (hn : ∀ i j, 0 ≤ p i j)
    (hc : ∀ j, ∑ i, p i j = 1) (hr : ∀ i, ∑ j, p i j ≤ (n:ℝ)/m)
    (hf : Free p)
    (hs : ((Finset.univ.filter fun i => ∑ j, p i j < (n:ℝ)/m).card : ℝ) ≤
      ((m:ℝ)-Fintype.card A)*((n:ℝ)/m)) :
    edges p ≤ Fintype.card B + D m n := by
  classical
  let P := fun i => ∑ j, p i j < (n:ℝ)/m
  let e := fun i => (n:ℝ)/m - ∑ j, p i j
  let t := fun i => ⌊e i⌋₊
  let f := fun i => e i - (t i : ℝ)
  have hfloor (i) : (t i : ℝ) ≤ e i := Nat.floor_le (sub_nonneg.mpr (hr i))
  have hfrac (i) : 0 ≤ f i := sub_nonneg.mpr (hfloor i)
  have hlt (i) : f i ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (e i))).le
  have hz (i) (hi : ¬ P i) : f i = 0 := by
    have h : e i = 0 := sub_eq_zero.mpr (le_antisymm (not_lt.mp hi) (hr i))
    simp [f, t, h]
  have hcount : Fintype.card B + ((∑ i, t i) + Fintype.card {i // P i}) ≤ n := by
    have h₀ : ∑ i, (t i : ℝ) ≤ ∑ i, e i := sum_le_sum (fun i _ => hfloor i)
    simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h₀
    rw [sum_comm] at h₀
    simp only [hc, sum_const, card_univ, nsmul_eq_mul, mul_one] at h₀
    have hmul : (m:ℝ) * ((n:ℝ)/m) = n := mul_div_cancel₀ _ (by positivity)
    have h₁ : (Fintype.card {i // P i} : ℝ) ≤
        ((m:ℝ)-Fintype.card A)*((n:ℝ)/m) := by
      rw [Fintype.card_subtype]
      exact hs
    have h₂ : (Fintype.card B : ℝ) + ((∑ i, (t i : ℝ)) + Fintype.card {i // P i}) ≤ n := by
      linarith
    exact_mod_cast h₂
  let k := n - (Fintype.card B + ((∑ i, t i) + Fintype.card {i // P i}))
  have hb : Fintype.card B + Fintype.card (Slots t P k) = n := by
    simp only [Slots, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, k]
    omega
  refine finish_patch hm hmn p ha hn hc hf (reserve t P k f) hb ?_ ?_ ?_
    (reserve_private t P k f) ?_
  · rintro i (y|y|y)
    · simp only [reserve]; split <;> norm_num
    · simp only [reserve]; split
      · exact hfrac _
      · exact le_rfl
    · exact le_rfl
  · intro i
    rw [reserve_row t P k f hz i]
    exact add_sub_cancel _ _
  · rintro (y|y|y)
    · simp [reserve]
    · simpa [reserve] using hlt y.val
    · simp [reserve]
  · intro i y z hy hy' hz hz'
    obtain ⟨_,rfl⟩ := reserve_partial t P k f i y hy hy'
    obtain ⟨_,rfl⟩ := reserve_partial t P k f i z hz hz'
    rfl

end Transport.Average
