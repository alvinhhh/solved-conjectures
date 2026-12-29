import ClusterBonus
import ClusterBound

/-! Schilling, Vermutung 6.2.3. The proposed family misses the minimum
by more than 9/280 draws for every k ≥ 2. -/
namespace Cluster
noncomputable section
open Finset
open scoped ENNReal

variable {k : ℕ}

theorem target_one (hk : 2 ≤ k) : 1 ≤ target k := by
  have hh : 0 ≤ H k := by linarith only [H_two_le hk]
  exact le_add_of_nonneg_left (by positivity : 0 ≤ ((k:ℝ)+1) * H k)

theorem proposed_lower (hk : 2 ≤ k) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (ht : k*b + 3*k*a = 1) :
    ENNReal.ofReal (target k - 1/10) < total (weight b (fun _ : Fin k => a)) (incomplete k) := by
  have hs : 3 * ∑ _i : Fin k, a = 3*k*a := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hp := weight_valid (k := k) hb (fun _ => ha) (by rw [hs, ht])
  have ht' : 0 ≤ target k - 1/10 := by linarith only [target_one hk]
  rcases (show 0 ≤ 3*(k:ℝ)*a from by positivity).eq_or_lt with hq|hq
  · rw [zero_spokes hp (hs.trans hq.symm)]
    exact ENNReal.ofReal_lt_top
  rcases le_or_gt (3*(k:ℝ)*a) (4*b) with hu|hu
  · have hb' : 0 < b := by linarith only [hq,hu]
    have hc := (base_cost hp hb' hq hs).sub (saving_cost hp hb' ha)
    refine lt_of_lt_of_le ?_ (hc.lower hp (incomplete_nonneg k) base_le)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht').mpr (moderate_bound hk hb' hq ht hu)
  · have ha' : 0 < a := pos_of_mul_pos_right hq (by positivity)
    have hc : 0 < b+a := by positivity
    have hr := representative_cost hp hc
    refine lt_of_lt_of_le ?_ (hr.lower hp (incomplete_nonneg k) representative_le)
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht').mpr (large_bound hk hc ht hu)

theorem schilling_lower (hk : 2 ≤ k) (α : ℝ) (σ : Equiv.Perm (Point k))
    (h : IsTripleLaw (schilling k α σ)) :
    ENNReal.ofReal (target k - 1/10) < expectedDraws (schilling k α σ) := by
  have hkp : 0 < k := by omega
  have hkr : (0:ℝ) < k := by exact_mod_cast hkp
  obtain ⟨ha, hq⟩ := (schilling_valid hkp α σ).mp h
  rw [schilling, relabeled_expectation]
  refine proposed_lower hk (div_nonneg (sub_nonneg.mpr hq) hkr.le) ha ?_
  rw [mul_div_cancel₀ _ hkr.ne', sub_add_cancel]

def uniformRate (k : ℕ) : ℝ := 1/((k:ℝ)+1)
def focused (i j : Fin k) : ℝ := if j=i then uniformRate k / 3 else 0
def competitor (i : Fin k) : Law k := law (weight (uniformRate k) (focused i)) packet

theorem rate_pos (k : ℕ) : 0 < uniformRate k := by unfold uniformRate; positivity

theorem focused_mass (i : Fin k) : 3 * ∑ j, focused i j = uniformRate k := by
  simp [focused]
  ring

theorem focused_valid (i : Fin k) : Valid (weight (uniformRate k) (focused i)) := by
  have hp := rate_pos k
  refine weight_valid hp.le ?_ ?_
  · intro j
    unfold focused
    split <;> positivity
  · rw [focused_mass, ← add_one_mul, uniformRate, mul_div_cancel₀ _ (by positivity)]

theorem competitor_valid (i : Fin k) : IsTripleLaw (competitor i) :=
  law_valid (focused_valid i) packet_size

theorem competitor_anchor (i j : Fin k) :
    competitor i (packet (j,none)) = uniformRate k :=
  law_mass _ packet_injective _

theorem competitor_spoke (i j : Fin k) (l : Fin 3) :
    competitor i (packet (j,some l)) = focused i j :=
  law_mass _ packet_injective _

theorem competitor_upper (hk : 2 ≤ k) (i : Fin k) :
    expectedDraws (competitor i) ≤ ENNReal.ofReal (target k - 37/280) := by
  have hp := focused_valid i
  have hb := rate_pos k
  have hc := (base_cost hp hb hb (focused_mass i)).sub (bonus_cost hp hb i)
  have hm : H k / uniformRate k + delay (uniformRate k) (uniformRate k) k = target k := by
    rw [delay_self hb, uniformRate, target]
    field_simp
  have he : uniformRate k = 1/(((k-1:ℕ):ℝ)+2) := by
    rw [uniformRate, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    ring
  rw [hm, show focused i i = uniformRate k / 3 from ite_eq_left rfl, gain_eq (k-1) he] at hc
  rw [competitor, literal_expectation]
  exact (hc.upper hp (incomplete_nonneg k) (bonus_upper i)).trans
    (ENNReal.ofReal_le_ofReal (sub_le_sub_left (gain_lower (by omega : 1 ≤ k-1)) _))

theorem strict_gap (hk : 2 ≤ k) (i : Fin k) (α : ℝ) (σ : Equiv.Perm (Point k))
    (h : IsTripleLaw (schilling k α σ)) :
    expectedDraws (competitor i) + ENNReal.ofReal (9/280) < expectedDraws (schilling k α σ) := by
  refine lt_of_le_of_lt ?_ (schilling_lower hk α σ h)
  have ht : 0 ≤ target k - 37/280 := by linarith only [target_one hk]
  calc
    _ ≤ ENNReal.ofReal (target k - 37/280) + ENNReal.ofReal (9/280) :=
      add_le_add_left (competitor_upper hk i) _
    _ = _ := by rw [← ENNReal.ofReal_add ht (by norm_num)]; congr 1; ring

theorem no_proposed_minimizer (hk : 2 ≤ k) (α : ℝ) (σ : Equiv.Perm (Point k)) :
    ¬ Minimum (schilling k α σ) := by
  intro h
  let i : Fin k := ⟨0,by omega⟩
  exact (not_le_of_gt (strict_gap hk i α σ h.1))
    ((h.2 _ (competitor_valid i)).trans le_self_add)

theorem schilling_623_false (hk : 2 ≤ k) :
    ¬ ∃ α : ℝ, ∀ μ : Law k, Minimum μ ↔ ∃ σ : Equiv.Perm (Point k), μ = schilling k α σ := by
  rintro ⟨α,h⟩
  exact no_proposed_minimizer hk α (Equiv.refl _) ((h _).mpr ⟨_,rfl⟩)

end
end Cluster
