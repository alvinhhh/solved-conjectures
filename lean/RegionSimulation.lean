import RegionBase
import RegionBias
import RegionForkBound
import RegionGate
import RegionMass
import RegionMix
import RegionPairKernel
import RegionQuotient
import RegionShort
import RegionSplit

noncomputable section
open Classical Finset SketchLimit
namespace SketchRegion

variable {n k : ℕ} {a b : ℝ} {V : Type} [Fintype V] [AddCommGroup V] [Module Bit V]

omit [Fintype V] in
private theorem ratio {B : Cube n →ₗ[Bit] V} {c : V} (hg : Gate k a b)
    (hgood : Good k B c) (y : V) :
    beta a b * out b B y ≤ out b B (y+c) := by
  have ha := hg.1
  have hab := hg.2.1
  have hb := hg.2.2.1
  have ht : 0 < odds b := div_pos (by linarith) (by linarith)
  have ht1 : odds b < 1 := (div_lt_one (by linarith : 0 < 1-b)).2 (by linarith)
  refine mass_ratio hg hgood ?_ ?_ y
  · intro d hd
    by_cases hz : d = 0
    · rw [hz, pow_zero]
      unfold beta
      linarith
    exact (hg.mono hd).bound.trans
      (short_bound ht ht1 (Nat.pos_of_ne_zero hz) (hg.mono hd).root_bound)
  · intro d s hd hs
    have hbeta : 0 ≤ beta a b := by unfold beta; linarith
    apply le_trans _ (fork_bound ht ht1 (by omega : 0 < k) hg.root_bound hd hs)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbeta hg.bound 2) (sq_nonneg _)

/-- Every linear image of size at most 2^k is a stochastic postprocessing
of k raw coordinates for both parameters simultaneously. -/
theorem simulate (hg : Gate k a b) (hv : Fintype.card V ≤ 2^k)
    (A : Cube n →ₗ[Bit] V) : Sim k a b (out a A) (out b A) := by
  induction n generalizing k V with
  | zero => exact sim_small A (Nat.zero_le _)
  | succ n ih =>
    by_cases hsmall : n + 1 ≤ k
    · exact sim_small A hsmall
    by_cases he : n = k
    · subst n
      obtain ⟨B,h,hs⟩ := one_split A hv
      rw [hs a, hs b]
      exact sim_pair B h hg
    cases k with
    | zero =>
      rw [pow_zero] at hv
      exact sim_trivial A hv
    | succ k =>
      obtain ⟨B,c,hgood,hs⟩ := good_split A hv (by omega : k+1 < n)
      rw [hs a, hs b]
      have hdel := ih hg hv B
      by_cases hc : c = 0
      · have hzero : ∀ (p : ℝ) (P : V → ℝ), step p c P = P := by
          intro p P
          ext y
          rw [step, hc, add_zero]
          ring
        rwa [hzero, hzero]
      obtain ⟨W, _, _, _, π, hw, ho, hp⟩ := pair_quotient c hc hv
      have hproj := ih (hg.mono k.le_succ) hw (π.comp B)
      have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hg.1.trans hg.2.1).le, hg.2.2.1.le.trans (by norm_num)⟩
      have hq (y : V) : 0 ≤ out b B y := by
        unfold out
        exact sum_nonneg fun x _ => by split <;> first | exact mass_nonneg hb x | exact le_rfl
      obtain ⟨R,D,U,T,hd,hn,ha,hb'⟩ := bias_weights hg c _ hq (ratio hg hgood)
      exact sim_combine π _ _ _ _ hdel hproj (out_pair hc π hp B a)
        (out_pair hc π hp B b) (sum_pair hc π hp ho) R D U T hd hn (ha _) hb'

end SketchRegion
