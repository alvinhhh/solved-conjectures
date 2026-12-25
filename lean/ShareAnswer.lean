import ShareScale
import ShareCells
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Free choice of two distinct persons and of both maximin partitions.
The construction works for every real guarantee above 30/31. -/
namespace PairShares

theorem positive (k : ℕ) (i : Person) (g : Item) : 0 < scaled k i g := by
  have h := (by decide +kernel : ∀ j t, 0 < marks j t) i g
  exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)

theorem loss {k : ℕ} (hk : 1536 < k) {i j : Person} (hne : i ≠ j)
    {p q x : Partition}
    (hp : ∀ r, 31*k+512 ≤ value (scaled k i) p r)
    (hq : ∀ r, 31*k+512 ≤ value (scaled k j) q r)
    (hw : Whole p q x) :
    ∃ a, value (scaled k a) x a ≤ 30*k+1536 := by
  have hg : Whole (intended i) (intended j) x :=
    fun g t e f => hw g t (forced hk i p hp g t e) (forced hk j q hq g t f)
  obtain ⟨a,ha⟩ := base_loss x ⟨i,j,hne,hg⟩
  refine ⟨a, ?_⟩
  rw [value_scale, Nat.mul_comm k]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha)
    ((value_bound _ _ _).trans_eq (mark_total a))

/-- At scale 8192 every share is 254464, but keeping the intersections
of even one freely chosen pair forces a strict shortfall at 38/39. -/
theorem witness :
    (∀ i, Maximin (scaled 8192 i) (intended i) 254464) ∧
    ∀ i j : Person, i ≠ j → ∀ p q x : Partition,
      Maximin (scaled 8192 i) p 254464 → Maximin (scaled 8192 j) q 254464 →
      Whole p q x → ∃ a, 39 * value (scaled 8192 a) x a < 38 * 254464 := by
  refine ⟨mms 8192, ?_⟩
  intro i j h p q x hp hq hw
  obtain ⟨a,ha⟩ := loss (k := 8192) (by decide) h hp.1 hq.1 hw
  exact ⟨a, by omega⟩

/-- For three people and twelve goods there is no uniform guarantee
strictly greater than 30/31 with the pairwise restriction. -/
theorem pairwise_upper (α : ℝ) (hα : 30/31 < α) :
    ∃ (u : Market) (t : ℕ), 0 < t ∧ (∀ i g, 0 < u i g) ∧
      (∀ i, ∃ p, Maximin (u i) p t) ∧
      ∀ i j : Person, i ≠ j → ∀ p q x : Partition,
        Maximin (u i) p t → Maximin (u j) q t →
        Whole p q x → ∃ a, (value (u a) x a : ℝ) < α * t := by
  have ha : 0 < 31*α-30 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1536 (1536 / (31*α-30)))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hkn : 1536 < k := by exact_mod_cast hk1
  have gap := (div_lt_iff₀ ha).mp hk2
  refine ⟨scaled k, 31*k+512, by omega, positive k, fun i => ⟨intended i, mms k i⟩, ?_⟩
  intro i j ne p q x hp hq hw
  obtain ⟨a,hu⟩ := loss hkn ne hp.1 hq.1 hw
  refine ⟨a, ?_⟩
  have hu' : (value (scaled k a) x a : ℝ) ≤ 30*(k:ℝ)+1536 := by exact_mod_cast hu
  push_cast
  linarith

end PairShares

#print axioms PairShares.positive
#print axioms PairShares.loss
#print axioms PairShares.witness
#print axioms PairShares.pairwise_upper
