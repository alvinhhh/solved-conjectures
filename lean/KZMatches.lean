import KZTrial

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth

variable {n q : ℕ} {f g : ZMod q → ℝ}

/-- Every minimum tie used in the doubling argument is enforced on the whole face. -/
def Matches (n : ℕ) (g : ZMod q → ℝ) : Prop :=
  ∀ i r j s k d : ℕ, i ≤ n+3 → r < 6 → j ≤ n+3 → s < 6 → k ≤ n+2 → used d →
  (6*i+r)+(6*j+s) = 12*k+d → cost i r + cost j s = score d * 2^k →
  g (left n i r) + g (left n j s) + g (right n k d) = 1

theorem matches_of_retains
    (hx : ∀ i ≤ n+3, ∀ r < 6, f (left n i r) = input n i r)
    (hy : ∀ k ≤ n+2, ∀ d, used d → f (right n k d) = output n k d)
    (hf : Retains f g) : Matches n g := by
  intro i r j s k d hi hr hj hs hk hd he hm
  apply hf
  · have ha : left n i r + left n j s + right n k d = 1 := by
      unfold left right
      omega
    simpa using congrArg (fun z : ℤ => (z : ZMod q)) ha
  rw [hx i hi r hr,hx j hj s hs,hy k hk d hd]
  unfold input output
  rw [← hm, Nat.cast_add]
  ring

set_option maxHeartbeats 800000 in
theorem matches_ties (h : Matches n g) :
    Ties n (fun i r => g (left n i r)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨?_,?_,?_,?_⟩
    · exact add_right_cancel ((h i 1 i 5 i 6 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 0 (i+1) 0 i 6 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)
    · exact add_right_cancel ((h i 2 i 5 i 7 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 1 (i+1) 0 i 7 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)
    · exact add_right_cancel ((h i 3 i 5 i 8 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 2 (i+1) 0 i 8 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)
    · exact add_right_cancel ((h i 4 i 5 i 9 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 3 (i+1) 0 i 9 (by omega) (by decide) (by omega) (by decide) (by omega)
        (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)
  · intro i hi
    exact add_right_cancel ((h (i+1) 0 (i+1) 1 (i+1) 1 (by omega) (by decide) (by omega) (by decide) (by omega)
      (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 2 (i+1) 5 (i+1) 1 (by omega) (by decide) (by omega) (by decide) (by omega)
      (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)
  · intro i hi
    exact add_right_cancel ((h (i+1) 4 (i+1) 5 (i+1) 9 (by omega) (by decide) (by omega) (by decide) (by omega)
      (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).trans (h i 4 (i+2) 5 (i+1) 9 (by omega) (by decide) (by omega) (by decide) (by omega)
      (by unfold used; decide) (by omega) (by norm_num [cost,coeff,score,pow_succ]; ring)).symm)

end CyclicGrowth

#print axioms CyclicGrowth.Matches
#print axioms CyclicGrowth.matches_of_retains
#print axioms CyclicGrowth.matches_ties
