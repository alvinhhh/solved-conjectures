import SignatureIID
import SignatureMasks
import SignatureRanks
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
noncomputable section

namespace LifeSignature

/-- Joint law of six independent lifetimes with common distribution μ. -/
def joint (μ : Measure ℝ) : Measure Life := Measure.pi fun _ : Idx => μ

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance joint_probability : IsProbabilityMeasure (joint μ) := by
  unfold joint
  infer_instance

/-- Exchangeability gives equal probabilities for any two masks of one size. -/
theorem event_eq (k : ℕ) {m n : Mask} (h : size m = size n) :
    (joint μ).real (event k m) = (joint μ).real (event k n) := by
  obtain ⟨e,rfl⟩ := mask_perm h
  have pre : (fun x : Life => x ∘ e) ⁻¹' event k (m ∘ e) = event k m := by
    ext x
    change remaining (x ∘ e) k = m ∘ e ↔ remaining x k = m
    rw [remaining_comp]
    exact ⟨fun he => funext fun i => by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun he (e.symm i),
      fun he => congrArg (fun z => z ∘ e) he⟩
  rw [← pre]
  exact (iid_permute μ e).measureReal_preimage (event_measurable _ _).nullMeasurableSet

private theorem fiber_sum (k : ℕ) (S : Finset Mask) :
    (∑ m ∈ S, (joint μ).real (event k m)) =
      (joint μ).real {x | remaining x k ∈ S} := by
  exact sum_measureReal_preimage_singleton (μ := joint μ) S (f := fun x => remaining x k)
    (fun m _ => event_measurable k m)

variable [NullSingletonClass μ]

theorem event_probability {k : ℕ} (hk : k ≤ 6) {m : Mask} (hm : size m = 6 - k) :
    (joint μ).real (event k m) = (k.factorial : ℝ) * (6-k).factorial / 720 := by
  let S := Finset.univ.filter fun z : Mask => size z = 6-k
  have total : (joint μ).real {x | remaining x k ∈ S} = 1 := by
    rw [← probReal_univ (μ := joint μ)]
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂joint μ, Function.Injective x from iid_injective μ] with x hx
    exact propext ⟨fun _ => mem_univ _, fun _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, remaining_size hx hk⟩⟩
  rw [← fiber_sum] at total
  have eq : ∀ z ∈ S, (joint μ).real (event k z) = (joint μ).real (event k m) :=
    fun _ hz => event_eq μ k ((Finset.mem_filter.mp hz).2.trans hm.symm)
  rw [Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul] at total
  have count : (S.card : ℝ) * k.factorial * (6-k).factorial = 720 := by
    exact_mod_cast mask_count hk
  apply (eq_div_iff (by norm_num : (720 : ℝ) ≠ 0)).2
  calc
    _ = (S.card * (joint μ).real (event k m)) * k.factorial * (6-k).factorial := by
      rw [← count]
      ring
    _ = _ := by rw [total, one_mul]

theorem live_measurable (w : System) (k : ℕ) : MeasurableSet (live w k) := by
  have he : live w k = ⋃ m : Mask, ⋃ (_ : w (pack m) = true), event k m := by
    ext x
    simp only [live, event, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, h'⟩ => h' ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => event_measurable _ _

theorem live_probability (w : System) {k : ℕ} (hk : k ≤ 6) :
    (joint μ).real (live w k) = (alive w k : ℝ) / 720 := by
  let S := Finset.univ.filter fun z : Mask => size z = 6-k ∧ w (pack z) = true
  have he : live w k =ᵐ[joint μ] {x | remaining x k ∈ S} := by
    filter_upwards [show ∀ᵐ x ∂joint μ, Function.Injective x from iid_injective μ] with x hx
    apply propext
    simp only [S, live, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, remaining_size hx hk,
      true_and]
  have eq : ∀ z ∈ S, (joint μ).real (event k z) =
      (k.factorial : ℝ) * (6-k).factorial / 720 :=
    fun _ hz => event_probability μ hk (Finset.mem_filter.mp hz).2.1
  have hcount : S.card * k.factorial * (6-k).factorial = alive w k := alive_count w k
  rw [measureReal_congr he, ← fiber_sum, Finset.sum_congr rfl eq, Finset.sum_const,
    nsmul_eq_mul, ← hcount, Nat.cast_mul, Nat.cast_mul]
  ring

/-- The signature is the law of the failure rank under the product measure. -/
def signature (w : System) (i : ℕ) : ℝ := (joint μ).real (fails w i)

theorem signature_eq {w : System} (hw : coherent w = true) {i : ℕ} (hi : i ≤ 6) :
    signature μ w i = (mass w i : ℝ) / 720 := by
  have hs := live_nested hw (Nat.sub_le i 1)
  have h0 : i - 1 ≤ 6 := (Nat.sub_le i 1).trans hi
  have hle := measureReal_mono (μ := joint μ) hs
  rw [live_probability μ w hi, live_probability μ w h0] at hle
  have hnat : alive w i ≤ alive w (i-1) := by
    exact_mod_cast (show (alive w i : ℝ) ≤ alive w (i-1) by linarith)
  rw [signature, fails, measureReal_sdiff hs (live_measurable w i),
    live_probability μ w hi, live_probability μ w h0, mass, Nat.cast_sub hnat, sub_div]

end LifeSignature
