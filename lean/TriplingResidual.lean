import TriplingBase
import TriplingOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Tripling
open Finset
variable {α : Type*} [Fintype α] (s : α → ℕ → ℝ) (P : Order α)

/-- Least normalized score seen through step i. Only i ≥ 1 is used. -/
def envelope (K i : ℕ) : ℝ :=
  (Icc 1 (max 1 i)).inf' ⟨1, mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
    fun j => window (s (P.pick j)) j (3*j) / width K j

private theorem len (K i : ℕ) : ((min (3*i) K - i : ℕ) : ℝ) = width K i := by
  unfold width
  exact congrArg Nat.cast (show min (3*i) K - i = min (2*i) (K-i) by omega)

private theorem width_pos {K i : ℕ} (hi : i ∈ Ico 1 K) : 0 < width K i := by
  rw [← len]
  obtain ⟨_,_⟩ := mem_Ico.mp hi
  exact Nat.cast_pos.mpr (by omega)

theorem envelope_le {i j : ℕ} (K : ℕ) (hj : j ∈ Icc 1 i) :
    envelope s P K i ≤ window (s (P.pick j)) j (3*j) / width K j := by
  exact inf'_le (fun j => window (s (P.pick j)) j (3*j) / width K j)
    (show j ∈ Icc 1 (max 1 i) from mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (le_max_right _ _)⟩)

theorem envelope_nonneg (hn : ∀ x t, 0 ≤ s x t) (K i : ℕ) :
    0 ≤ envelope s P K i := by
  unfold envelope
  apply le_inf'
  intro j _
  exact div_nonneg (sum_nonneg fun t _ => hn _ t) (Nat.cast_nonneg _)

theorem envelope_anti (K : ℕ) : Antitone (envelope s P K) := by
  intro i j hij
  unfold envelope
  apply le_inf'
  intro k hk
  exact inf'_le _ (show k ∈ Icc 1 (max 1 j) from
    mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (max_le_max_left _ hij)⟩)

theorem selected (ha : ∀ x, AntitoneOn (s x) (Set.Ici 1))
    {K i : ℕ} (hi : i ∈ Ico 1 K) (hn : ∀ x t, 0 ≤ s x t) :
    capacity K i * envelope s P K i ≤ window (s (P.pick i)) i K := by
  obtain ⟨hi1,hiK⟩ := mem_Ico.mp hi
  have hd := width_pos hi
  have hx := envelope_le s P K (mem_Icc.mpr ⟨hi1,le_rfl⟩)
  have hy := avg_mono _ (ha (P.pick i)) hi1 (b := min (3*i) K) (by omega)
    (c := i) (d := 3*i) (by omega) le_rfl (min_le_left _ _)
  rw [len,show 3*i-i=2*i by omega,Nat.cast_mul,Nat.cast_ofNat] at hy
  refine le_trans ?_ (window_mono (s (P.pick i)) (hn _) (le_refl i) (min_le_right (3*i) K))
  have hip : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hx' := (le_div_iff₀ hd).mp hx
  have hy' := (div_le_div_iff₀ (by positivity) hd).mp hy
  unfold capacity
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hx' hd.le]

private theorem left_mono (hn : ∀ x t, 0 ≤ s x t) (ha : ∀ x, AntitoneOn (s x) (Set.Ici 1))
    (x : α) : AntitoneOn (left s P x) (Set.Ici 1) := by
  intro i hi j hj hij
  unfold left
  split_ifs with hi' hj'
  · exact ha x hi hj hij
  · omega
  · exact hn _ _
  · exact le_rfl

private theorem left_nonneg (hn : ∀ x t, 0 ≤ s x t) (x : α) (t : ℕ) :
    0 ≤ left s P x t := by
  unfold left
  split
  · exact hn _ _
  · exact le_rfl

theorem left_average (hn : ∀ x t, 0 ≤ s x t) (ha : ∀ x, AntitoneOn (s x) (Set.Ici 1))
    (hg : Greedy s P) {K i : ℕ} (hi : i ∈ Ico 1 K) (hK : K ≤ Fintype.card α + 1)
    (x : α) : window (left s P x) i (min (3*i) K) ≤ width K i * envelope s P K i := by
  obtain ⟨hi1,hiK⟩ := mem_Ico.mp hi
  rw [mul_comm (width K i), ← div_le_iff₀ (width_pos hi)]
  unfold envelope
  apply le_inf'
  intro j hj
  rw [max_eq_right hi1] at hj
  obtain ⟨hj1,hji⟩ := mem_Icc.mp hj
  have av := avg_mono _ (left_mono s P hn ha x) hj1
    (b := min (3*j) K) (by omega) (c := i) (d := min (3*i) K) (by omega) hji (by omega)
  rw [len, len] at av
  apply av.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hx : j ≤ P.time x
  · apply le_trans _ (hg j (mem_Icc.mpr ⟨hj1,by omega⟩) x hx)
    apply le_trans _ (window_mono (s x) (hn x) (le_refl j) (min_le_left (3*j) K))
    apply sum_le_sum
    intro t _
    simp only [left]
    split
    · exact le_rfl
    · exact hn _ _
  · have zero : window (left s P x) j (min (3*j) K) = 0 := by
      apply sum_eq_zero
      intro t ht
      have := (mem_Ico.mp ht).1
      exact ite_eq_right (by omega)
    rw [zero]
    exact sum_nonneg fun t _ => hn _ t

variable [Nonempty α]

theorem missed_anti (hn : ∀ x t, 0 ≤ s x t) (K : ℕ) : Antitone (missed s P K) := by
  intro i j hij
  unfold missed
  apply sup'_le
  intro x hx
  exact le_sup'_of_le _ hx (window_mono _ (left_nonneg s P hn x) hij le_rfl)

theorem missed_zero {i K : ℕ} (h : K ≤ i) : missed s P K i = 0 := by
  apply sup'_eq_of_forall
  intro x _
  simp [window, Ico_eq_empty_of_le h]

theorem recurrence (hn : ∀ x t, 0 ≤ s x t) (ha : ∀ x, AntitoneOn (s x) (Set.Ici 1))
    (hg : Greedy s P) {K i : ℕ} (hi : i ∈ Ico 1 K) (hK : K ≤ Fintype.card α + 1) :
    missed s P K i ≤ width K i * envelope s P K i + missed s P K (3*i) := by
  unfold missed
  apply sup'_le
  intro x hx
  obtain ⟨_,_⟩ := mem_Ico.mp hi
  rw [window_split _ (show i ≤ min (3*i) K by omega) (min_le_right _ _)]
  apply add_le_add (left_average s P hn ha hg hi hK x)
  apply le_sup'_of_le _ hx
  by_cases h : 3*i ≤ K
  · rw [min_eq_left h]
  · simp [window, min_eq_right (show K ≤ 3*i by omega), Ico_eq_empty_of_le (show K ≤ 3*i by omega)]

end Tripling

#print axioms Tripling.envelope
#print axioms Tripling.envelope_le
#print axioms Tripling.envelope_nonneg
#print axioms Tripling.envelope_anti
#print axioms Tripling.selected
#print axioms Tripling.left_average
#print axioms Tripling.missed_anti
#print axioms Tripling.missed_zero
#print axioms Tripling.recurrence
