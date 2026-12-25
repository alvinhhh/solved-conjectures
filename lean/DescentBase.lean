import DescentCore

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace XRayDescent

/-- Values 0,2,2,4,5,6,7,7,8,9,10 on the eleven sites. -/
def coarse (i : ℕ) : ℕ :=
  i + if i = 1 ∨ (3 ≤ i ∧ i ≤ 6) then 1 else 0

def fine : ℕ → ℕ := spread 2 coarse

def levels (t : ℕ) : ℕ :=
  t + if t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 13 then 1 else 0

def fineLevels (t : ℕ) : ℕ := levels ((t+1)/2)

theorem normalized_coarse : Normalized 11 coarse := by
  unfold Normalized
  decide +kernel

theorem normalized_fine : Normalized 21 fine := by
  unfold Normalized
  decide +kernel

theorem coarse_min : IsTable 11 coarse levels := by
  unfold IsTable
  decide +kernel

theorem fine_min : IsTable 21 fine fineLevels := by
  unfold IsTable
  decide +kernel

private def delta (i : ℕ) : ℕ := if i = 0 ∨ i = 2 then 1 else 0

private def tag (t : ℕ) : ℕ :=
  if t = 0 ∨ t = 2 ∨ t = 4 then 2 else if t ≤ 12 then 1 else 0

private theorem delta_sum (i j : Fin 11) (h : Tight 11 coarse i j) :
    delta i.val + delta j.val = tag (i.val + j.val) := by
  have key : ∀ a b : Fin 11, coarse a.val + coarse b.val = levels (a.val + b.val) →
      delta a.val + delta b.val = tag (a.val + b.val) := by decide +kernel
  exact key i j ((table_iff coarse_min i j).mp h)

theorem coarse_not_ray : ¬ Ray 11 coarse := by
  intro hr
  let z : Fin 11 → ℝ := fun i => delta i.val
  have h : Compatible 11 coarse z := by
    intro i j k l hij hkl he
    have e : delta i.val + delta j.val = delta k.val + delta l.val := by
      rw [delta_sum i j hij, delta_sum k l hkl, he]
    unfold z
    exact_mod_cast e
  obtain ⟨a,b,c,eq⟩ := (hr.2 z).mp h
  have h₀ := eq 0
  have h₁ := eq 1
  have h₂ := eq 2
  have h₇ := eq 7
  change ((0 : ℕ) : ℝ) = a + b * ((7 : ℕ) : ℝ) + c * ((7 : ℕ) : ℝ) at h₇
  norm_num [z, delta, coarse] at h₀ h₁ h₂ h₇
  linarith


end XRayDescent

#print axioms XRayDescent.coarse
#print axioms XRayDescent.fine
#print axioms XRayDescent.levels
#print axioms XRayDescent.fineLevels
#print axioms XRayDescent.normalized_coarse
#print axioms XRayDescent.normalized_fine
#print axioms XRayDescent.coarse_min
#print axioms XRayDescent.fine_min
#print axioms XRayDescent.coarse_not_ray
