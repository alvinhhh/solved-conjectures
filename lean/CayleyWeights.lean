import CayleyPeel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A multiplicative weight on the fibres of a word leads to a recurrence
by choosing the positions of the smallest letter. Normalization by the
factorial removes the binomial coefficient.
-/

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open scoped Classical
open Finset

variable {ι κ : Type}

def score [Fintype ι] (upper : Bool) (f : Word ι) : ℝ :=
  if upper then (2 / 3 : ℝ) ^ (heavy f.val).card
  else if Twice f.val then 1 else 0

def coeff (upper : Bool) (j : ℕ) : ℝ :=
  if upper then (if 2 ≤ j then 2 / 3 else 1)
  else if j ≤ 2 then 1 else 0

theorem twice_reindex (e : ι ≃ κ) (f : κ → ℕ) :
    Twice (f ∘ e) ↔ Twice f := by
  constructor
  · intro h a b c h₁ h₂
    simpa using h (e.symm a) (e.symm b) (e.symm c)
      (by simpa using h₁) (by simpa using h₂)
  · intro h a b c h₁ h₂
    simpa using h (e a) (e b) (e c) h₁ h₂

theorem score_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) (b : Bool) (f : Word κ) :
    score b (reindex e f) = score b f := by
  have hh : heavy (f.val ∘ e) = heavy f.val := heavy_reindex e.symm f.val
  simp only [score, reindex, hh, twice_reindex]

theorem score_insert [Fintype ι] [DecidableEq ι] (b : Bool)
    (s : {s : Finset ι // s.Nonempty}) (f : Word (Rest s.val)) :
    score b (insertZero s f) = coeff b s.val.card * score b f := by
  cases b
  · by_cases h : s.val.card ≤ 2 <;> simp [score, coeff, twice_insertZero, h]
  · by_cases h : 2 ≤ s.val.card <;>
      simp [score, coeff, card_heavy_insertZero, h, pow_add, mul_comm]

def total (b : Bool) (n : ℕ) : ℝ := ∑ f : Word (Fin n), score b f
def normalized (b : Bool) (n : ℕ) : ℝ := total b n / n.factorial

theorem total_eq [Fintype ι] (b : Bool) {n : ℕ} (h : Fintype.card ι = n) :
    (∑ f : Word ι, score b f) = total b n := by
  let e := Fintype.equivFinOfCardEq h
  exact Fintype.sum_equiv (relabel e.symm) _ _ fun f => (score_reindex e.symm b f).symm

private theorem peel_sum (b : Bool) (n : ℕ) (hn : 0 < n) :
    total b n = ∑ s : {s : Finset (Fin n) // s.Nonempty},
      coeff b s.val.card * total b (n - s.val.card) := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold total
  rw [← Equiv.sum_comp (peel (Fin n)).symm, Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  have hc : Fintype.card (Rest s.val) = n - s.val.card := by
    unfold Rest
    rw [Fintype.card_subtype_compl (· ∈ s.val), Fintype.card_fin, Fintype.card_coe]
  change _ = coeff b s.val.card * total b (n - s.val.card)
  rw [← total_eq b hc, mul_sum]
  exact sum_congr rfl fun f _ => score_insert b s f

theorem group_by_size (n : ℕ) (F : ℕ → ℝ) :
    (∑ s : {s : Finset (Fin n) // s.Nonempty}, F s.val.card) =
      ∑ i ∈ range n, (n.choose (i+1) : ℝ) * F (i+1) := by
  let u := (univ : Finset (Fin n))
  let v := u.powerset.filter (fun s => s.Nonempty)
  have hv : ∀ s : Finset (Fin n), s ∈ v ↔ s.Nonempty := by simp [v,u]
  let G := fun j : ℕ => if 0 < j then F j else 0
  calc
    _ = ∑ s ∈ v, F s.card := (sum_subtype v hv (fun s => F s.card)).symm
    _ = ∑ s ∈ u.powerset, G s.card := by
      unfold v
      rw [sum_filter]
      simp only [G, card_pos]
    _ = ∑ j ∈ range (n+1), (n.choose j : ℝ) * G j := by
      rw [sum_powerset]
      have hu : u.card = n := by simp [u]
      rw [hu]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_powersetCard j u G, hu, nsmul_eq_mul]
    _ = _ := by rw [sum_range_succ']; simp [G]

theorem normalized_step (b : Bool) (n : ℕ) (hn : 0 < n) :
    normalized b n = ∑ i ∈ range n,
      coeff b (i+1) / (i+1).factorial * normalized b (n - (i+1)) := by
  unfold normalized
  rw [peel_sum b n hn, group_by_size n (fun j => coeff b j * total b (n-j)), sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hc : (n.choose (i+1) : ℝ) * (i+1).factorial * (n-(i+1)).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range.mp hi : i+1 ≤ n)
  have h₁ : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₂ : (0 : ℝ) < (i+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₃ : (0 : ℝ) < (n-(i+1)).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [← hc]
  ring

theorem normalized_zero (b : Bool) : normalized b 0 = 1 := by
  let f : Word (Fin 0) := ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  let : Unique (Word (Fin 0)) := ⟨⟨f⟩, fun g => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  have ht : Twice f.val := fun i => Fin.elim0 i
  have hh : heavy f.val = ∅ := by
    ext a
    simp only [mem_heavy, notMem_empty, iff_false]
    rintro ⟨i, _⟩
    exact Fin.elim0 i
  rw [normalized, total, Fintype.sum_unique]
  change score b f / (Nat.factorial 0 : ℝ) = 1
  simp [score, ht, hh]

end CayleyAvoid
