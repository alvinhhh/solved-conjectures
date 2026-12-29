import HungLaw

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

private theorem rank_neg {n i r : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (hr : 1 ≤ r) (hn : r ≤ n) (hsum : i + r = n + 1) :
    rankVal (fun l => -x l) i = -rankVal x r := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨j, hj, _⟩ := unique_position (a := r - 1) (by omega : r - 1 ≤ k) x hx
    have hneg : Function.Injective (fun l => -x l) :=
      fun _ _ h => hx (neg_injective h)
    have he : (Finset.univ.filter fun l => ¬ x l < x j) =
        insert j (Finset.univ.filter fun l => x j < x l) := by
      ext l
      simp [le_iff_eq_or_lt, hx.eq_iff, eq_comm]
    have hcount := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l => x l < x j)
    have hself : j ∉ (Finset.univ.filter fun l => x j < x l) := by simp
    rw [he, Finset.card_insert_of_notMem hself, Finset.card_univ, Fintype.card_fin] at hcount
    rw [rank_eq x j hx (i := r) (by omega)]
    apply rank_eq _ j hneg
    simp only [neg_lt_neg_iff]
    omega

/-- Negating the observations reverses the order of the adjacent ranks. -/
theorem rho_reflect (n i : ℕ) (hi : 1 ≤ i) (hn : i < n) {Q : ℝ → ℝ}
    (hc : Continuous Q) (hs : StrictMonoOn Q (Set.Icc 0 1)) :
    rho (Measure.map (fun t => -Q t) unitLaw) n i =
      rho (Measure.map Q unitLaw) n (n-i) := by
  have transfer (f : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) :
      (∫ x, f (rankVal x i) (rankVal x (i+1))
        ∂sample (Measure.map (fun t => -Q t) unitLaw) n) =
      ∫ x, f (-rankVal x (n-i+1)) (-rankVal x (n-i)) ∂sample (Measure.map Q unitLaw) n := by
    have hleft : Measurable (fun x : Fin n → ℝ => f (rankVal x i) (rankVal x (i+1))) :=
      hf.comp ((rank_measurable hi hn.le).prodMk (rank_measurable (i := i+1) (by omega) hn))
    have hright : Measurable (fun x : Fin n → ℝ => f (-rankVal x (n-i+1)) (-rankVal x (n-i))) :=
      hf.comp ((rank_measurable (n := n) (i := n-i+1) (by omega) (by omega)).neg.prodMk
        (rank_measurable (n := n) (i := n-i) (by omega) (by omega)).neg)
    have hneg : Measurable (fun t => -Q t) := hc.neg.measurable
    rw [integral_sample_map hneg hleft, integral_sample_map hc.measurable hright]
    apply integral_congr_ae
    filter_upwards [distinct_sample n, sample_support n] with x hx hmem
    have hy : Function.Injective (fun j => Q (x j)) :=
      fun j l h => hx (hs.injOn (hmem j) (hmem l) h)
    exact congrArg₂ f
      (rank_neg (i := i) (r := n-i+1) _ hy (by omega) (by omega) (by omega))
      (rank_neg (i := i+1) (r := n-i) _ hy (by omega) (by omega) (by omega))
  dsimp only [rho]
  rw [transfer (fun a b => a * b) (measurable_fst.mul measurable_snd),
      transfer (fun a _ => a) measurable_fst, transfer (fun _ b => b) measurable_snd,
      transfer (fun a _ => a ^ 2) (measurable_fst.pow_const 2),
      transfer (fun _ b => b ^ 2) (measurable_snd.pow_const 2)]
  simp only [integral_neg, neg_sq, neg_mul_neg, mul_comm]

end HungSample
