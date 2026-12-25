import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CyclicGrowth

/-- Ties on five antidiagonals in the six-column pattern. -/
def Ties (n : ℕ) (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ i ≤ n+2,
    u i 1 + u i 5 = u i 0 + u (i+1) 0 ∧
    u i 2 + u i 5 = u i 1 + u (i+1) 0 ∧
    u i 3 + u i 5 = u i 2 + u (i+1) 0 ∧
    u i 4 + u i 5 = u i 3 + u (i+1) 0) ∧
  (∀ i ≤ n+1, u (i+1) 0 + u (i+1) 1 = u i 2 + u (i+1) 5) ∧
  (∀ i ≤ n, u (i+1) 4 + u (i+1) 5 = u i 4 + u (i+2) 5)

def step (u : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := u i 1 - u i 0

def gap (u : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := step u (i+1) - step u i

variable {u : ℕ → ℕ → ℝ} {n : ℕ}

private theorem double_gap (h : Ties n u) (i : ℕ) (hi : i ≤ n) :
    gap u (i+1) = 2 * gap u i := by
  obtain ⟨a,b,c,d⟩ := h.1 i (by omega)
  obtain ⟨e,f,g,k⟩ := h.1 (i+1) (by omega)
  have l := (h.1 (i+2) (by omega)).1
  have p := h.2.1 i (by omega)
  have r := h.2.1 (i+1) (by omega)
  have s := h.2.2 i hi
  unfold gap step
  linarith only [a,b,c,d,e,f,g,k,l,p,r,s]

theorem growth (h : Ties n u) (i : ℕ) (hi : i ≤ n+1) :
    gap u i = 2^i * gap u 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [double_gap h i (by omega), ih (by omega), pow_succ]
    ring

private theorem four_step (h : Ties n u) (i : ℕ) (hi : i ≤ n+2) :
    4 * step u i = u i 4 - u i 0 := by
  obtain ⟨a,b,c,d⟩ := h.1 i hi
  unfold step
  linarith only [a,b,c,d]

theorem small_gap (h : Ties n u) (hu : ∀ i j, u i j ∈ Set.Icc (0 : ℝ) 1) :
    2 ^ (n+2) * gap u 0 ≤ 1 := by
  have he := growth h (n+1) le_rfl
  have h1 := four_step h (n+2) le_rfl
  have h2 := four_step h (n+1) (by omega)
  change step u (n+2) - step u (n+1) = _ at he
  rw [show n+2 = n+1+1 from rfl, pow_succ]
  linarith only [he,h1,h2,(hu (n+2) 4).2,(hu (n+2) 0).1,(hu (n+1) 4).1,(hu (n+1) 0).2]

/-- D clears the denominators of the whole array. -/
def Clears {ι : Type} (D : ℕ) (v : ι → ℝ) : Prop :=
  0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℝ) * v i = z

theorem denominator (h : Ties n u) (hu : ∀ i j, u i j ∈ Set.Icc (0 : ℝ) 1)
    (hg : 0 < gap u 0) {D : ℕ} (hd : 0 < D)
    (hz : ∀ i j, ∃ z : ℤ, (D : ℝ) * u i j = z) : 2 ^ (n+2) ≤ D := by
  obtain ⟨a,ha⟩ := hz 0 0
  obtain ⟨b,hb⟩ := hz 0 1
  obtain ⟨c,hc⟩ := hz 1 0
  obtain ⟨d,he⟩ := hz 1 1
  have e : (D : ℝ) * gap u 0 = ((d-c-(b-a) : ℤ) : ℝ) := by
    unfold gap step
    push_cast
    simp only [mul_sub, ha, hb, hc, he]
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hpos : 0 < ((d-c-(b-a) : ℤ) : ℝ) := e ▸ mul_pos hd' hg
  have hint : (1 : ℤ) ≤ d-c-(b-a) := by
    have : (0 : ℤ) < d-c-(b-a) := by exact_mod_cast hpos
    omega
  have hOne : (1 : ℝ) ≤ D * gap u 0 := by rw [e]; exact_mod_cast hint
  have hn := le_trans (small_gap h hu) hOne
  have hle := le_of_mul_le_mul_right hn hg
  exact_mod_cast hle

end CyclicGrowth

#print axioms CyclicGrowth.Ties
#print axioms CyclicGrowth.step
#print axioms CyclicGrowth.gap
#print axioms CyclicGrowth.growth
#print axioms CyclicGrowth.small_gap
#print axioms CyclicGrowth.Clears
#print axioms CyclicGrowth.denominator
