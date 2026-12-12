import PivotCondition
import PivotMean
import PivotPower

namespace GLT

private theorem subs_positive (b : List ℕ) (f : ℕ → ℕ → ℕ → ℚ)
    (hf : ∀ i j w, 0 ≤ f i j w) : 0 ≤ subs b f := by
  induction b generalizing f with
  | nil => exact hf _ _ _
  | cons a b ih =>
    rw [subs]
    exact ih _ (fun _ _ _ => add_nonneg (hf _ _ _) (hf _ _ _))

theorem score_nonneg (b : List ℕ) (m : ℕ) (T : ℤ) : 0 ≤ score b m T :=
  subs_positive b _ (fun _ _ _ => term_nonneg _ _ _ _)

theorem half_boundary (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) : 2 * score b m T ≤ 1 := by
  rw [score_eq_shapley]
  have h : shapley b m T ≤ ((m:ℚ)+b.sum-1)/(2*((m:ℚ)+b.sum)) :=
    unit_power_bound b m T hb hl hu
  have hp : 0 < (m:ℚ)+b.sum := by exact_mod_cast (show 0<m+b.sum by omega)
  have he : ((m:ℚ)+b.sum-1)/(2*((m:ℚ)+b.sum)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- A two-sided estimate on marked power times the quota. -/
def Sandwich (b : List ℕ) (m t : ℕ) : Prop :=
  (t:ℚ) * (1 - score b m t) ≤ cap b m t ∧
    cap b m t ≤ 2 * t * (1 - score b m t)

private theorem condition_sandwich (b : List ℕ) (m t : ℕ) (ht : 0 < t)
    (hle : t ≤ m) (hb : 0 < b.sum) (hu : Sandwich b (m-1) t)
    (hd : ∀ (a : ℕ) (c : List ℕ), b.Perm (a :: c) → Sandwich c m t) :
    Sandwich b m t := by
  unfold Sandwich at *
  constructor
  · have h := condition_last (-(t:ℚ)) (-1) (-(t:ℚ)) b m t ht hle hb
      (by linarith [hu.1]) (by intro a c h; linarith [(hd a c h).1])
    linarith
  · have h := condition_last (2*(t:ℚ)) 1 (2*(t:ℚ)) b m t ht hle hb
      (by linarith [hu.2]) (by intro a c h; linarith [(hd a c h).2])
    linarith

private theorem reflect_small (b : List ℕ) (m : ℕ) (hx : 0 < b.sum)
    (hs : b.sum ≤ m) (ih : Sandwich b m b.sum) : Sandwich b m (m+1) := by
  have he : score b m (↑(m+1:ℕ)) = score b m b.sum := by
    rw [← score_reflect b m (b.sum:ℤ)]
    congr 1
    omega
  have hx' : (0:ℚ) < b.sum := by exact_mod_cast hx
  have ht : 0 < (m:ℚ)+1 := by positivity
  unfold Sandwich at *
  rw [cap_small b m b.sum hx hs le_rfl] at ih
  rw [cap_boundary, min_eq_right (by omega : b.sum ≤ m+1), he, Nat.cast_add, Nat.cast_one]
  have h₁ := (le_div_iff₀ ht).mp ih.1
  have h₂ := (div_le_iff₀ ht).mp ih.2
  constructor
  · apply le_of_mul_le_mul_left _ hx'
    linarith
  · apply le_of_mul_le_mul_left _ hx'
    linarith

/-- For t ≤ m the comparison quantity is the mean truncated marked
weight before the t-th unit. For t = m+1 it is the truncated total. -/
theorem cap_sandwich (b : List ℕ) (m t : ℕ) (hb : ∀ a ∈ b, 0 < a)
    (ht : 0 < t) (hl : t ≤ m+1) (hu : t ≤ m+b.sum) : Sandwich b m t := by
  by_cases hx : 0 < b.sum
  · by_cases h : t ≤ m
    · apply condition_sandwich b m t ht h hx
      · exact cap_sandwich b (m-1) t hb ht (by omega) (by omega)
      · intro a c p
        have hlen := p.length_eq
        rw [List.length_cons] at hlen
        exact cap_sandwich c m t (fun d hd => hb d (p.mem_iff.mpr (List.mem_cons_of_mem a hd)))
          ht hl (by omega)
    · have he : t = m+1 := by omega
      subst t
      by_cases hs : b.sum ≤ m
      · exact reflect_small b m hx hs (cap_sandwich b m b.sum hb hx (by omega) (by omega))
      · have hhalf := half_boundary b m (↑(m+1:ℕ)) hb (by omega) (by omega)
        have hp : 0 ≤ ((m+1:ℕ):ℚ) := by positivity
        unfold Sandwich
        rw [cap_boundary, min_eq_left (by omega : m+1 ≤ b.sum)]
        constructor
        · linarith [mul_nonneg hp (score_nonneg b m (↑(m+1:ℕ)))]
        · linarith [mul_le_mul_of_nonneg_left hhalf hp]
  · have he : b = [] := by
      cases b with
      | nil => rfl
      | cons a b =>
        have hpos := hb a (by simp)
        rw [List.sum_cons] at hx
        omega
    subst b
    have h : t ≤ m := by omega
    simp [Sandwich, score, cap, subs, term, ht, h]
termination_by (t, m+b.length)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · apply Prod.Lex.right
    have he := p.length_eq
    rw [List.length_cons] at he
    omega
  · exact Prod.Lex.left _ _ (by omega)

#print axioms GLT.cap_sandwich
end GLT
