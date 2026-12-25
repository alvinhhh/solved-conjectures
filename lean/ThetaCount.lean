import ThetaCuts
import ThetaUnique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation

/-! The number of distinct fixed words obtained from the cuts of a word. -/
namespace ThetaWords

variable {α : Type*}

instance successDecidable [DecidableEq α] (τ : α → α) (v : List α) (i : ℕ) :
    Decidable (Success τ v i) :=
  inferInstanceAs (Decidable (i ≤ v.length ∧ (Out τ v i).reverse.map τ = Out τ v i))

/-- The positions of all successful cuts, including both ends. -/
def successfulCuts [DecidableEq α] (τ : α → α) (v : List α) : Finset ℕ :=
  (Finset.range (v.length + 1)).filter (Success τ v)

/-- The distinct fixed words obtained from successful cuts. -/
def fixedOutputs [DecidableEq α] (τ : α → α) (v : List α) : Finset (List α) :=
  (successfulCuts τ v).image (Out τ v)

theorem mem_successfulCuts [DecidableEq α] {τ : α → α} {v : List α} {i : ℕ} :
    i ∈ successfulCuts τ v ↔ Success τ v i := by
  rw [successfulCuts, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

/-- A word is counted exactly when some successful cut produces it. -/
theorem mem_fixedOutputs [DecidableEq α] {τ : α → α} {v u : List α} :
    u ∈ fixedOutputs τ v ↔ ∃ i : ℕ, Success τ v i ∧ Out τ v i = u := by
  simp only [fixedOutputs, Finset.mem_image, mem_successfulCuts]

/-- The same membership condition, stated directly in terms of the word and its cuts. -/
theorem mem_fixedOutputs_iff [DecidableEq α] {τ : α → α} {v u : List α} :
    u ∈ fixedOutputs τ v ↔
      u.reverse.map τ = u ∧ ∃ i : ℕ, i ≤ v.length ∧
        ((v.drop i).reverse.map τ) ++ v.take i = u := by
  rw [mem_fixedOutputs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi.2, i, hi.1, rfl⟩
  · rintro ⟨hu, i, hi, rfl⟩
    exact ⟨i, ⟨hi, hu⟩, rfl⟩

/-- A word that is not fixed has at most three successful cuts, given the bound on squares. -/
theorem cuts_bound [Inhabited α] [DecidableEq α] {v : List α} {τ : α → α}
    (ht : Function.Involutive τ) (hv : v.reverse.map τ ≠ v)
    (hf : ∀ (w : ℕ → α) (n a b c : ℕ), ¬Mirror τ w 0 n → Rep τ w n a → Rep τ w n b →
      Rep τ w n c → a < b → b < c →
      (∀ d : ℕ, c < d → Rep τ w n d → False) ∧
      (∀ j : ℕ, 0 < j → 2 * j < n → Middle τ w n j → False)) :
    (successfulCuts τ v).card ≤ 3 := by
  by_contra hcard
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (successfulCuts τ v).card by omega)
  have hs : ∀ m : Fin 4, Success τ v (t.orderEmbOfFin htc m) := fun m =>
    mem_successfulCuts.mp (hts (t.orderEmbOfFin_mem htc m))
  have hmono := (t.orderEmbOfFin htc).strictMono
  obtain ⟨i, j, k, l, h01, h12, h23, s0, s1, s2, s3⟩ : ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧
      Success τ v i ∧ Success τ v j ∧ Success τ v k ∧ Success τ v l :=
    ⟨_, _, _, _, hmono (show (0 : Fin 4) < 1 by decide), hmono (show (1 : Fin 4) < 2 by decide),
      hmono (show (2 : Fin 4) < 3 by decide), hs 0, hs 1, hs 2, hs 3⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → α, ∀ x : ℕ, x < v.length → w x = v.reverse[x]! :=
    ⟨fun y => v.reverse[y]!, fun _ _ => rfl⟩
  have hm : ¬Mirror τ w 0 v.length := fun h => hv ((reverse_mirror ht hw).mp h)
  have hl : l < v.length := by
    refine lt_of_le_of_ne s3.1 ?_
    intro he
    have h := s3.2
    rw [he, Out, List.drop_length, List.take_length, List.reverse_nil, List.map_nil,
      List.nil_append] at h
    exact hv h
  by_cases hj : 2 * j ≤ v.length
  · have h := middle_unique ht hm (cut_to_middle ht hw s0 (by omega))
      (cut_to_middle ht hw s1 hj)
    omega
  · have r1 := cut_to_rep ht hw s1 (by omega) (by omega)
    have r2 := cut_to_rep ht hw s2 (by omega) (by omega)
    have r3 := cut_to_rep ht hw s3 (by omega) hl
    have h := hf w v.length _ _ _ hm r3 r2 r1 (by omega) (by omega)
    by_cases hi : v.length ≤ 2 * i
    · exact h.1 _ (by omega) (cut_to_rep ht hw s0 hi (by omega))
    · have m0 := cut_to_middle ht hw s0 (by omega)
      by_cases hz : i = 0
      · subst hz
        exact hm m0.center
      · exact h.2 i (by omega) (by omega) m0

/-- A word that is not fixed gives at most three fixed words, given the bound on squares. -/
theorem count_bound {α : Type*} [Inhabited α] [DecidableEq α] {v : List α} {τ : α → α}
    (ht : Function.Involutive τ) (hv : v.reverse.map τ ≠ v)
    (hf : ∀ (w : ℕ → α) (n a b c : ℕ), ¬Mirror τ w 0 n → Rep τ w n a → Rep τ w n b →
      Rep τ w n c → a < b → b < c →
      (∀ d : ℕ, c < d → Rep τ w n d → False) ∧
      (∀ j : ℕ, 0 < j → 2 * j < n → Middle τ w n j → False)) :
    (fixedOutputs τ v).card ≤ 3 :=
  le_trans Finset.card_image_le (cuts_bound ht hv hf)

/-- Exchange the letters 0 and 1 and fix the letter 2. -/
def exampleMap : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The square of the word 1022221022. -/
def exampleWord : List (Fin 3) :=
  [1, 0, 2, 2, 2, 2, 1, 0, 2, 2, 1, 0, 2, 2, 2, 2, 1, 0, 2, 2]

theorem exampleMap_involutive : Function.Involutive exampleMap := by
  unfold Function.Involutive
  decide

theorem exampleWord_not_fixed : exampleWord.reverse.map exampleMap ≠ exampleWord := by
  decide

/-- The cuts at 10, 14 and 19 give three different fixed words. -/
theorem example_three_le : 3 ≤ (fixedOutputs exampleMap exampleWord).card := by
  have hs : ({10, 14, 19} : Finset ℕ).image (Out exampleMap exampleWord) ⊆
      fixedOutputs exampleMap exampleWord := by
    apply Finset.image_subset_image
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_successfulCuts]
    rcases hi with rfl | rfl | rfl <;> decide +kernel
  have hc : (({10, 14, 19} : Finset ℕ).image (Out exampleMap exampleWord)).card = 3 := by
    decide +kernel
  exact hc.symm.le.trans (Finset.card_le_card hs)

end ThetaWords

#print axioms ThetaWords.successDecidable
#print axioms ThetaWords.successfulCuts
#print axioms ThetaWords.fixedOutputs
#print axioms ThetaWords.mem_successfulCuts
#print axioms ThetaWords.mem_fixedOutputs
#print axioms ThetaWords.mem_fixedOutputs_iff
#print axioms ThetaWords.cuts_bound
#print axioms ThetaWords.count_bound
#print axioms ThetaWords.exampleMap
#print axioms ThetaWords.exampleWord
#print axioms ThetaWords.exampleMap_involutive
#print axioms ThetaWords.exampleWord_not_fixed
#print axioms ThetaWords.example_three_le
