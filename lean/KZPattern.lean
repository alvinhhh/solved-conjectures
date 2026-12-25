import KZBlocks
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true
namespace CyclicGrowth

def coeff (r : ℕ) : ℕ := if r = 5 then 3 else r+2

def cost (i r : ℕ) : ℕ := coeff r * 2^i

def used (d : ℕ) : Prop := d = 1 ∨ (6 ≤ d ∧ d ≤ 9)

def score (d : ℕ) : ℕ := if d = 1 then 5 else d

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem table : ∀ r s a b : Fin 6,
    let d := 24 + r.val + s.val - 6*(a.val+b.val)
    (d = 1 ∨ (6 ≤ d ∧ d ≤ 9)) →
      score d * 2^(a.val+b.val) ≤ 4 * (coeff r.val * 2^b.val + coeff s.val * 2^a.val) := by
  decide +kernel

theorem coeff_bounds {r : ℕ} (hr : r < 6) : 2 ≤ coeff r ∧ coeff r ≤ 6 := by
  unfold coeff
  split <;> omega

theorem score_le {d : ℕ} (hd : used d) : score d ≤ 9 := by
  unfold used at hd
  unfold score
  split <;> omega

private theorem far {d i r k : ℕ} (hd : used d) (hr : r < 6) (hi : k+3 ≤ i) :
    score d * 2^k ≤ cost i r := by
  calc
    _ ≤ 2 * 2^(k+3) := by
      rw [pow_add]
      have h := Nat.mul_le_mul_right (2^k) (score_le hd)
      omega
    _ ≤ _ := Nat.mul_le_mul (coeff_bounds hr).1 (Nat.pow_le_pow_right (by decide) hi)

theorem minimum {d i r j s k : ℕ} (hd : used d) (hr : r < 6) (hs : s < 6)
    (he : (6*i+r)+(6*j+s) = 12*k+d) :
    score d * 2^k ≤ cost i r + cost j s := by
  by_cases hi : k+3 ≤ i
  · exact le_add_right (far hd hr hi)
  by_cases hj : k+3 ≤ j
  · exact le_add_left (far hd hs hj)
  have hd' : d = 1 ∨ (6 ≤ d ∧ d ≤ 9) := hd
  let a := k+2-i
  let b := k+2-j
  have ha : i+a = k+2 := by unfold a; omega
  have hb : j+b = k+2 := by unfold b; omega
  have h := table ⟨r,hr⟩ ⟨s,hs⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  change let t := 24+r+s-6*(a+b); (t=1 ∨ (6 ≤ t ∧ t ≤ 9)) →
    score t * 2^(a+b) ≤ 4 * (coeff r * 2^b + coeff s * 2^a) at h
  rw [show 24+r+s-6*(a+b)=d by omega] at h
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℕ)^(a+b) by positivity)
  calc
    _ = (score d * 2^(a+b)) * 2^k := by ring
    _ ≤ 4 * (coeff r * 2^b + coeff s * 2^a) * 2^k :=
      Nat.mul_le_mul_right _ (h hd')
    _ = coeff r * 2^(k+2) * 2^b + coeff s * 2^(k+2) * 2^a := by ring
    _ = coeff r * 2^(i+a) * 2^b + coeff s * 2^(j+b) * 2^a := by rw [ha,hb]
    _ = _ := by unfold cost; ring

end CyclicGrowth

#print axioms CyclicGrowth.coeff
#print axioms CyclicGrowth.cost
#print axioms CyclicGrowth.used
#print axioms CyclicGrowth.score
#print axioms CyclicGrowth.coeff_bounds
#print axioms CyclicGrowth.score_le
#print axioms CyclicGrowth.minimum
