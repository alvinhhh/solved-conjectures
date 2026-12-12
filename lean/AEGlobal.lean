import AEDefs
import IVPhi
import IVInterpret

namespace AERound
open Finset SSI Inverse

variable {α : Type} [DecidableEq α] [Fintype α]

private theorem rounded_monotone (K : Finset α) (v : Game α) (hm : Monotone v) :
    Monotone (rounded K v) := by
  intro S T hST
  have h : slice K v (S ∩ K) (1/2) ≤ slice K v (T ∩ K) (1/2) := by
    refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hm ?_) ?_
    · exact Finset.union_subset_union (Finset.inter_subset_inter hST (Subset.refl K))
        (Subset.refl B)
    · exact mass_nonneg _ (fun _ => by constructor <;> norm_num) _ _
  simp only [rounded, majority]
  split <;> split <;> linarith

private theorem outside_zero (K : Finset α) (v : Game α) {i : α} (hi : i ∈ Kᶜ) :
    phi (rounded K v) i = 0 := by
  unfold phi
  refine sum_eq_zero fun S _ => ?_
  have hs : insert i S ∩ K = S ∩ K := by
    ext j
    by_cases h : j = i
    · subst j
      simp [mem_compl.mp hi]
    · simp [h]
  simp only [rounded, hs, sub_self, mul_zero]

private theorem nonneg_power (v : Game α) (hm : Monotone v) (i : α) : 0 ≤ phi v i := by
  unfold phi
  refine sum_nonneg fun S _ => mul_nonneg ?_ (sub_nonneg.mpr (hm (subset_insert i S)))
  unfold coeff
  positivity

theorem global_bound (K : Finset α) (v : Game α) (hm : Monotone v) (hb : Binary v)
    (hi : ∀ i ∈ K, |phi (rounded K v) i - phi v i| ≤ factor K.card * tail K v) :
    Monotone (rounded K v) ∧ Binary (rounded K v) ∧
    (∀ i ∈ Kᶜ, phi (rounded K v) i = 0) ∧
    (∑ i, |phi (rounded K v) i - phi v i|) ≤ (1 + (K.card:ℝ)*factor K.card) * tail K v := by
  -- The threshold defines a binary output even for real-valued inputs.
  have _input_binary := hb
  refine ⟨rounded_monotone K v hm, ?_, fun _ h => outside_zero K v h, ?_⟩
  · intro S
    simp only [rounded,majority]
    split <;> simp
  · have hK := sum_le_sum hi
    rw [sum_const, nsmul_eq_mul] at hK
    have ht : ∑ i ∈ Kᶜ, |phi (rounded K v) i - phi v i| = tail K v := by
      refine sum_congr rfl fun i h => ?_
      rw [outside_zero K v h, zero_sub, abs_neg, abs_of_nonneg (nonneg_power v hm i)]
    rw [← sum_add_sum_compl K, ht]
    linarith only [hK]

-- If the endpoints fail, monotonicity forces the rounded game to be constant.
-- Its power vector would then have distance one from that of the input.
theorem simple_of_error (K : Finset α) (v : Game α) (hv : Simple v)
    (hm : Monotone (rounded K v)) (hb : Binary (rounded K v))
    (he : (∑ i, |phi (rounded K v) i - phi v i|) < 1) : Simple (rounded K v) := by
  have nc (c : ℝ) (hc : ∀ S, rounded K v S = c) : False := by
    have hp (i : α) : phi (rounded K v) i = 0 := by
      unfold phi
      refine sum_eq_zero fun S _ => ?_
      rw [hc (insert i S),hc S,sub_self,mul_zero]
    apply (not_le.mpr he)
    calc
      1 = ∑ i, phi v i := (phi_sum hv).symm
      _ ≤ ∑ i, |phi (rounded K v) i - phi v i| := by
        refine sum_le_sum fun i _ => ?_
        rw [hp i, zero_sub, abs_neg]
        exact le_abs_self _
  refine ⟨hm,hb,?_,?_⟩
  · rcases hb ∅ with h | h
    · exact h
    · exfalso
      apply nc 1
      intro S
      rcases hb S with hs | hs
      · linarith only [h,hs,hm (empty_subset S)]
      · exact hs
  · rcases hb univ with h | h
    · exfalso
      apply nc 0
      intro S
      rcases hb S with hs | hs
      · exact hs
      · linarith only [h,hs,hm (subset_univ S)]
    · exact h

end AERound

#print axioms AERound.global_bound
#print axioms AERound.simple_of_error
