import DyadicExchange
import DyadicExistence
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace DyadicMeans
variable {k m : ℕ} {p : ℕ → ℝ}

theorem distinct (ht : Tail k p) (hp : ∀ i, 0 < p i) {a : Code m} (hb : Best p a) :
    Function.Injective a := by
  intro j l he
  by_contra hj
  choose g hg using nearest_attains a
  let b (i : ℕ) := if g i = j then l else g i
  have hh (i : ℕ) : nearest a i = (x i - a (b i))^2 := by
    rw [hg i]
    by_cases hi : g i = j
    · simp only [b, hi, ite_true, he]
    · simp only [b, ite_eq_right hi]
  obtain ⟨i, hi⟩ := all_used ht hp hb hh j
  change (if g i = j then l else g i) = j at hi
  split at hi
  · exact hj hi.symm
  · contradiction

theorem sorted_exists (ht : Tail k p) (hp : ∀ i, 0 < p i) (m : ℕ) :
    ∃ b : Code m, StrictMono b ∧ Best p b := by
  obtain ⟨a, ha⟩ := best_exists ht hp m
  let s := Finset.univ.image a
  have hc : s.card = m+1 := by
    rw [show s = Finset.univ.image a from rfl,
      Finset.card_image_of_injective _ (distinct ht hp ha), Finset.card_univ, Fintype.card_fin]
  let b : Code m := s.orderEmbOfFin hc
  have hle (i : ℕ) : nearest b i ≤ nearest a i := by
    obtain ⟨j, hj⟩ := nearest_attains a i
    have hm : a j ∈ Set.range b := by
      rw [show Set.range b = (s : Set ℝ) from s.range_orderEmbOfFin hc]
      exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    obtain ⟨l, hl⟩ := hm
    rw [hj, ← hl]
    exact nearest_le b i l
  have hcost : cost p b ≤ cost p a :=
    Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hle i) (hp i).le)
      (sums ht hp b) (sums ht hp a)
  exact ⟨b, (s.orderEmbOfFin hc).strictMono, fun c => hcost.trans (ha c)⟩

#print axioms distinct
#print axioms sorted_exists
end DyadicMeans
