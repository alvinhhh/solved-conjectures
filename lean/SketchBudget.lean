import SketchLimit
import SketchLift

/-!
# Unequal budgets for binary linear sketches

Cung, Girish and Telatar, arXiv:2611.03979, §3, Proposition 1, and
Girish, Cung and Telatar, arXiv:2601.10526, Theorem 1. Each encoder has the specified full row rank.
One kernel must work at both parameters. The finite-sum identities hold for
arbitrary real parameters, with the probability interpretation on [0,1].
-/

noncomputable section
namespace SketchLimit.Budget

variable {n a b k : ℕ} {p q : ℝ}

/-! ## Completing a surjection while preserving its initial rows -/

/-- A nonzero kernel vector gives a coordinate we can set independently. -/
private theorem free_coordinate (A : Sketch n k) (h : k < n) :
    ∃ (d : Cube n) (i : Fin n), A.map d = 0 ∧ d i = 1 := by
  have small : Fintype.card (Cube k) < Fintype.card (Cube n) := by
    simp only [Cube, Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card]
    exact Nat.pow_lt_pow_right one_lt_two h
  have hn : ¬ Function.Injective A.map :=
    fun hi => small.not_ge (Fintype.card_le_of_injective _ hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  refine ⟨x - y, i, by rw [map_sub, he, sub_self], ?_⟩
  exact (show ∀ t : Bit, t ≠ 0 → t = 1 by decide) _ hi

private theorem extend_one (A : Sketch n k) (h : k < n) :
    ∃ B : Sketch n (k + 1), ∀ x, (truncation (Nat.le_succ k)).map (B.map x) = A.map x := by
  obtain ⟨d, i, hd, hi⟩ := free_coordinate A h
  let L : Cube n →ₗ[Bit] Cube (k + 1) :=
    { toFun := fun x => Fin.snoc (A.map x) (x i)
      map_add' := by
        intro x y
        funext j
        cases j using Fin.lastCases <;> simp
      map_smul' := by
        intro c x
        funext j
        cases j using Fin.lastCases <;> simp }
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := A.onto (Fin.init y)
    let c := y (Fin.last k) - x i
    have hfirst : A.map (x + c • d) = Fin.init y := by simp [hx, hd]
    have hlast : (x + c • d) i = y (Fin.last k) := by
      simp [c, hi, smul_eq_mul]
    refine ⟨x + c • d, ?_⟩
    change (Fin.snoc (A.map (x + c • d)) ((x + c • d) i) : Cube (k + 1)) = y
    rw [hfirst, hlast, Fin.snoc_init_self]
  refine ⟨⟨L, onto⟩, fun x => ?_⟩
  funext j
  change (Fin.snoc (A.map x) (x i) : Cube (k + 1)) j.castSucc = A.map x j
  rw [Fin.snoc_castSucc]

/-- Extend any full-rank binary matrix to any feasible larger rank. -/
theorem extend_sketch (A : Sketch n k) (h : k ≤ a) (ha : a ≤ n) :
    ∃ B : Sketch n a, ∀ x, (truncation h).map (B.map x) = A.map x := by
  induction a, h using Nat.le_induction with
  | base => exact ⟨A, fun _ => rfl⟩
  | succ a h ih =>
    obtain ⟨B, hB⟩ := ih (Nat.le_of_succ_le ha)
    obtain ⟨C, hC⟩ := extend_one B ha
    refine ⟨C, fun x => ?_⟩
    change (truncation h).map ((truncation (Nat.le_succ a)).map (C.map x)) = _
    rw [hC, hB]

#print axioms extend_sketch

/-! ## Blackwell simulation across different output alphabets -/

abbrev Law (α : Type) := ℝ → (α → ℝ) → ℝ

/-- Expectation on the actual two messages, with independent uniform X and product noise Z. -/
def pair (A : Sketch n a) (B : Sketch n b) : Law (Cube a × Cube b) :=
  fun r f => (Fintype.card (Cube n) : ℝ)⁻¹ *
    ∑ x : Cube n, ∑ z : Cube n, mass r z * f (A.map x, B.map (x + z))

variable {α β γ : Type}

/-- A single row-stochastic matrix reproduces all target tests under both laws. -/
def Simulates (p q : ℝ) [Fintype β] (S : Law α) (T : Law β) : Prop :=
  ∃ K : α → β → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ r ∈ ({p, q} : Set ℝ), ∀ f : β → ℝ, T r f = S r (fun x => ∑ y, K x y * f y)

theorem Simulates.trans [Fintype β] [Fintype γ] {S : Law α} {T : Law β} {U : Law γ}
    (h : Simulates p q S T) (g : Simulates p q T U) : Simulates p q S U := by
  obtain ⟨K, hK, tK, sK⟩ := h
  obtain ⟨L, hL, tL, sL⟩ := g
  refine ⟨fun x z => ∑ y, K x y * L y z, ?_, ?_, ?_⟩
  · exact fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hK x y) (hL y z)
  · intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, tL, mul_one, tK]
  · intro r hr f
    rw [sL r hr, sK r hr]
    congr 1
    funext x
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

private theorem deterministic [Fintype β] {S : Law α} {T : Law β} (g : α → β)
    (h : ∀ r (f : β → ℝ), T r f = S r (fun x => f (g x))) : Simulates p q S T := by
  classical
  refine ⟨fun x y => if g x = y then 1 else 0, ?_, ?_, ?_⟩
  · intro x y
    by_cases he : g x = y <;> simp [he]
  · intro x
    simp
  · intro r _ f
    simpa only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq] using h r f

/-- Draw a fresh uniform word, then apply the same function at either parameter. -/
private theorem uniform [Fintype β] {S : Law α} {T : Law β} (g : α → Cube n → β)
    (h : ∀ r (f : β → ℝ), T r f = S r (fun x =>
      (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ w, f (g x w))) : Simulates p q S T := by
  classical
  let K := fun x y => (Fintype.card (Cube n) : ℝ)⁻¹ *
    ∑ w, if g x w = y then (1 : ℝ) else 0
  have pull (x : α) (f : β → ℝ) : (∑ y, K x y * f y) =
      (Fintype.card (Cube n) : ℝ)⁻¹ * ∑ w, f (g x w) := by
    simp only [K, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  refine ⟨K, ?_, ?_, ?_⟩
  · intro x y
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => by split <;> simp
  · intro x
    have ht := pull x (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    rw [ht]
    exact inv_mul_cancel₀ (by positivity)
  · intro r _ f
    simp only [pull]
    exact h r f

private theorem double_zero (z : Cube n) : z + z = 0 := by
  exact funext fun i => (show ∀ u : Bit, u + u = 0 by decide) (z i)

/-- Proposition 1, first coordinate. Translate X to W = X + Z for each fixed Z. -/
theorem from_left (A : Sketch n a) (B : Sketch n b) :
    Simulates p q (noise A) (pair A B) := by
  apply uniform (fun y w => (A.map w + y, B.map w))
  intro r f
  unfold pair noise
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 2
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun w => f (A.map w + A.map z, B.map w))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change f (A.map x, B.map (x + z)) = f (A.map (x + z) + A.map z, B.map (x + z))
  rw [map_add A.map, add_assoc, double_zero, add_zero]

/-- Proposition 1, second coordinate. Use W = X directly. -/
theorem from_right (A : Sketch n a) (B : Sketch n b) :
    Simulates p q (noise B) (pair A B) := by
  apply uniform (fun y w => (A.map w, B.map w + y))
  intro r f
  unfold pair noise
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  simp only [map_add B.map]

/-- For any asymmetric pair, one sketch at the smaller rank suffices. -/
theorem smaller_simulates (A : Sketch n a) (B : Sketch n b) :
    ∃ C : Sketch n (min a b), Simulates p q (noise C) (pair A B) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact ⟨A, from_left A B⟩
  · rw [min_eq_right hba]
    exact ⟨B, from_right A B⟩

/-- A common block of rows decodes its noise by adding the two restricted messages. -/
theorem decode_common (A : Sketch n a) (B : Sketch n b) (C : Sketch n k)
    (hka : k ≤ a) (hkb : k ≤ b)
    (hA : ∀ x, (truncation hka).map (A.map x) = C.map x)
    (hB : ∀ x, (truncation hkb).map (B.map x) = C.map x) :
    Simulates p q (pair A B) (noise C) := by
  apply deterministic (fun t => (truncation hka).map t.1 + (truncation hkb).map t.2)
  intro r f
  rw [← experiment_add]
  unfold pair experiment
  simp only [hA, hB]

/-- Every noise sketch at the smaller rank is recoverable from an exact-budget pair. -/
theorem realize_noise (ha : a ≤ n) (hb : b ≤ n) (C : Sketch n (min a b)) :
    ∃ (A : Sketch n a) (B : Sketch n b), Simulates p q (pair A B) (noise C) := by
  obtain ⟨A, hA⟩ := extend_sketch C (min_le_left a b) ha
  obtain ⟨B, hB⟩ := extend_sketch C (min_le_right a b) hb
  exact ⟨A, B, decode_common A B C _ _ hA hB⟩

/-! ## Universal comparisons -/

/-- The source can have any finite output size, including just the two short prefixes. -/
def BeatsPairs (p q : ℝ) (n a b : ℕ) (S : Law α) : Prop :=
  ∀ (A : Sketch n a) (B : Sketch n b), Simulates p q S (pair A B)

def GreatestPair (p q : ℝ) (A : Sketch n a) (B : Sketch n b) : Prop :=
  BeatsPairs p q n a b (pair A B)

/-- Both encoders use their entire budgets. -/
def Best (ha : a ≤ n) (hb : b ≤ n) (p q : ℝ) : Prop :=
  GreatestPair p q (truncation ha) (truncation hb)

/-- The two target families have precisely the same Blackwell upper bounds. -/
theorem beats_pairs_iff (ha : a ≤ n) (hb : b ≤ n) (S : Law α) :
    BeatsPairs p q n a b S ↔ ∀ C : Sketch n (min a b), Simulates p q S (noise C) := by
  constructor
  · intro h C
    obtain ⟨A, B, hd⟩ := realize_noise (p := p) (q := q) ha hb C
    exact (h A B).trans hd
  · intro h A B
    obtain ⟨C, hs⟩ := smaller_simulates (p := p) (q := q) A B
    exact (h C).trans hs

/-- A greatest pair exists exactly when a greatest smaller-rank noise sketch exists. -/
theorem exists_greatest_iff (ha : a ≤ n) (hb : b ≤ n) (p q : ℝ) :
    (∃ (A : Sketch n a) (B : Sketch n b), GreatestPair p q A B) ↔
      ∃ C : Sketch n (min a b), GreatestNoise p q C := by
  constructor
  · rintro ⟨A, B, h⟩
    obtain ⟨C, hs⟩ := smaller_simulates (p := p) (q := q) A B
    exact ⟨C, fun D => hs.trans ((beats_pairs_iff ha hb _).mp h D)⟩
  · rintro ⟨C, h⟩
    obtain ⟨A, B, hd⟩ := realize_noise (p := p) (q := q) ha hb C
    exact ⟨A, B, (beats_pairs_iff ha hb _).mpr fun D => hd.trans (h D)⟩

/-- Extra prefix bits on just one side can be generated from the short noise prefix. -/
theorem truncations_from_noise (ha : a ≤ n) (hb : b ≤ n) :
    Simulates p q (noise (truncation ((min_le_left a b).trans ha)))
      (pair (truncation ha) (truncation hb)) := by
  suffices ∀ {k : ℕ} (hk : k ≤ n), k = a ∨ k = b →
      Simulates p q (noise (truncation hk)) (pair (truncation ha) (truncation hb)) by
    exact this _ (min_choice a b)
  rintro k hk (rfl | rfl)
  · exact from_left _ _
  · exact from_right _ _

/-- Full-budget prefixes are optimal iff the shorter noise prefix is optimal. -/
theorem best_iff_greatest_noise (ha : a ≤ n) (hb : b ≤ n) (p q : ℝ) :
    Best ha hb p q ↔ GreatestNoise p q (truncation ((min_le_left a b).trans ha)) := by
  unfold Best GreatestPair
  rw [beats_pairs_iff ha hb]
  constructor
  · exact fun h C => (truncations_from_noise ha hb).trans (h C)
  · have hd : Simulates p q (pair (truncation ha) (truncation hb))
        (noise (truncation ((min_le_left a b).trans ha))) :=
      decode_common _ _ _ (min_le_left a b) (min_le_right a b) (fun _ => rfl) (fun _ => rfl)
    exact fun h C => hd.trans (h C)

/-- The paper's shorter pair of messages competes against all exact-budget pairs. -/
theorem common_prefix_iff_greatest_noise (ha : a ≤ n) (hb : b ≤ n) (p q : ℝ) :
    BeatsPairs p q n a b (experiment (truncation ((min_le_left a b).trans ha))
      (truncation ((min_le_left a b).trans ha))) ↔
      GreatestNoise p q (truncation ((min_le_left a b).trans ha)) := by
  let t := truncation ((min_le_left a b).trans ha)
  change BeatsPairs p q n a b (pair t t) ↔ GreatestNoise p q t
  rw [beats_pairs_iff ha hb]
  constructor
  · exact fun h C => (from_left t t).trans (h C)
  · have hd : Simulates p q (pair t t) (noise t) :=
      decode_common t t t le_rfl le_rfl (fun _ => rfl) (fun _ => rfl)
    exact fun h C => hd.trans (h C)

/-- Transfer to the equal-rank definition in SketchLimit, in either direction. -/
theorem best_iff_smaller_best (ha : a ≤ n) (hb : b ≤ n) (p q : ℝ) :
    Best ha hb p q ↔ SketchLimit.Best ((min_le_left a b).trans ha) p q :=
  (best_iff_greatest_noise ha hb p q).trans (SketchLimit.best_iff_greatest_noise _).symm

#print axioms Simulates.trans
#print axioms from_left
#print axioms from_right
#print axioms smaller_simulates
#print axioms decode_common
#print axioms realize_noise
#print axioms beats_pairs_iff
#print axioms exists_greatest_iff
#print axioms truncations_from_noise
#print axioms best_iff_greatest_noise
#print axioms common_prefix_iff_greatest_noise
#print axioms best_iff_smaller_best

end SketchLimit.Budget
