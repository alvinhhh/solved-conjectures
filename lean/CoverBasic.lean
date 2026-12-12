import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The number of residue classes covered by a system of congruences. -/
namespace CoverIndex
open Finset
noncomputable section

def mods (n : ℕ) : Finset ℕ := n.divisors.erase 1

def cell (n d a : ℕ) : Finset ℕ := (range n).filter fun x => x ≡ a [MOD d]

def points (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  s.biUnion fun d => cell n d (f d)

def hits (n : ℕ) (f : ℕ → ℕ) : Finset ℕ := points n (mods n) f

/-- Allow an arbitrary subset of the permitted moduli and one residue per modulus. -/
def counts (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun k =>
    ∃ s ⊆ mods n, ∃ f : ℕ → ℕ, #(points n s f) = k

lemma points_subset (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    points n s f ⊆ range n := by
  intro x hx
  obtain ⟨d, _, h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp h).1

lemma mem_counts {n : ℕ} {s : Finset ℕ} (hs : s ⊆ mods n) (f : ℕ → ℕ) :
    #(points n s f) ∈ counts n := by
  classical
  unfold counts
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), s, hs, f, rfl⟩
  simpa only [card_range] using card_le_card (points_subset n s f)

lemma counts_nonempty (n : ℕ) : (counts n).Nonempty :=
  ⟨_, mem_counts (Subset.rfl : mods n ⊆ mods n) (fun _ => 0)⟩

def r (n : ℕ) : ℕ := (counts n).max' (counts_nonempty n)

def rho (n : ℕ) : ℚ := (r n : ℚ) / n

def c (n : ℕ) : ℚ := 1 + rho n

def mass (n : ℕ) : ℚ := ∑ d ∈ mods n, (1 : ℚ) / d

lemma mem_mods {n d : ℕ} : d ∈ mods n ↔ d ≠ 1 ∧ d ∣ n ∧ n ≠ 0 := by
  rw [mods, mem_erase, Nat.mem_divisors]

lemma pos_of_mem {n d : ℕ} (hd : d ∈ mods n) : 0 < d :=
  Nat.pos_of_dvd_of_pos (mem_mods.mp hd).2.1 (Nat.pos_of_ne_zero (mem_mods.mp hd).2.2)

lemma mem_cell {n d a x : ℕ} : x ∈ cell n d a ↔ x < n ∧ x ≡ a [MOD d] := by
  rw [cell, mem_filter, mem_range]

lemma card_cell {n d : ℕ} (hd : d ∈ mods n) (a : ℕ) :
    #(cell n d a) = n / d := by
  rw [cell, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n (pos_of_mem hd),
    Nat.mod_eq_zero_of_dvd (mem_mods.mp hd).2.1]
  simp

lemma card_cell_rat {n d : ℕ} (hd : d ∈ mods n) (a : ℕ) :
    (#(cell n d a) : ℚ) = (n : ℚ) / d := by
  rw [card_cell hd, Nat.cast_div (mem_mods.mp hd).2.1 (by exact_mod_cast (pos_of_mem hd).ne')]

lemma card_points_le {n : ℕ} {s : Finset ℕ} (hs : s ⊆ mods n) (f : ℕ → ℕ) :
    #(points n s f) ≤ r n := le_max' _ _ (mem_counts hs f)

lemma card_hits_le (n : ℕ) (f : ℕ → ℕ) : #(hits n f) ≤ r n :=
  card_points_le (Subset.rfl : mods n ⊆ mods n) f

/-- Extending a partially specified system can only enlarge its union. -/
lemma attained (n : ℕ) : ∃ f : ℕ → ℕ, #(hits n f) = r n := by
  have hr : r n ∈ counts n := max'_mem _ _
  classical
  unfold counts at hr
  obtain ⟨_, s, hs, f, hf⟩ := mem_filter.mp hr
  refine ⟨f, le_antisymm (card_hits_le n f) ?_⟩
  rw [← hf]
  apply card_le_card
  intro x hx
  obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d, hs hd, hx⟩

lemma r_le (n : ℕ) : r n ≤ n := by
  obtain ⟨f, hf⟩ := attained n
  rw [← hf]
  simpa only [hits, card_range] using card_le_card (points_subset n (mods n) f)

lemma rho_nonneg (n : ℕ) : 0 ≤ rho n := by unfold rho; positivity

lemma rho_le_one {n : ℕ} (hn : 0 < n) : rho n ≤ 1 := by
  unfold rho
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < n), one_mul]
  exact_mod_cast r_le n

lemma rho_mul {n : ℕ} (hn : 0 < n) : rho n * n = r n := by
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)

lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

lemma rho_pos {n : ℕ} (hn : 1 < n) : 0 < rho n := by
  have hn' : 0 < n := by omega
  have hsub : 0 ∈ hits n (fun _ => 0) :=
    mem_biUnion.mpr ⟨n, mem_mods.mpr ⟨hn.ne', dvd_refl n, hn'.ne'⟩,
      mem_cell.mpr ⟨hn', Nat.ModEq.refl _⟩⟩
  have hr := lt_of_lt_of_le (card_pos.mpr ⟨0, hsub⟩) (card_hits_le n _)
  unfold rho
  positivity

@[simp] lemma c_one : c 1 = 1 := by
  obtain ⟨f, hf⟩ := attained 1
  simp [c, rho, ← hf, hits, points, mods]

end
end CoverIndex
