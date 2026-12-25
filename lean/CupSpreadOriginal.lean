import CupSpreadDomain
import CupSpreadScaling
import CupSpreadCup
import CupSpreadTargetArithmetic

namespace CupSpread

theorem original_move_zero {k : ℕ} {a b : State k} (h : OriginalMove a b)
    (z : Fin k) (hz : a z=0) : b z=0 := by
  rcases h with ⟨i,j,hij,hpos,hle,rfl⟩
  by_cases hzi : z=i
  · subst z
    omega
  · by_cases hzj : z=j
    · subst z
      omega
    · simp [hzi,hzj,hz]

theorem original_move_backwards_positive {k : ℕ} {a b : State k}
    (h : OriginalMove a b) (hb : Positive b) : Positive a := by
  intro z
  by_contra hn
  have hz : a z=0 := by omega
  have hbz := original_move_zero h z hz
  have := hb z
  omega

theorem original_move_to_positive_strict {k : ℕ} {a b : State k}
    (h : OriginalMove a b) (hb : Positive b) : Move a b := by
  rcases h with ⟨i,j,hij,hpos,hle,rfl⟩
  refine ⟨i,j,hij,?_,rfl⟩
  have := hb j
  simp only [Ne.symm hij,ite_false,ite_true] at this
  omega

theorem original_reach_to_positive_strict {k : ℕ} {a b : State k}
    (hr : OriginalReach a b) (hb : Positive b) : Reach a b := by
  revert hb
  induction hr with
  | refl => intro _; exact Reach.refl _
  | tail hr hm ih =>
    intro hb
    exact Reach.tail (ih (original_move_backwards_positive hm hb))
      (original_move_to_positive_strict hm hb)

theorem fair_reachability_same {k : ℕ} {a : State k} (ha : Positive a) :
    (∃ b, OriginalReach a b ∧ Fair b) ↔ ∃ b, Reach a b ∧ Fair b := by
  constructor
  · rintro ⟨b,hr,hf⟩
    exact ⟨b,original_reach_to_positive_strict hr (original_small_spread_positive ha hr hf),hf⟩
  · rintro ⟨b,hr,hf⟩
    exact ⟨b,reach_is_original ha hr,hf⟩

def OriginalAttains {k : ℕ} (a : State k) (s : ℕ) : Prop :=
  ∃ b, OriginalReach a b ∧ SpreadBound b s

def OriginalMinimumSpread {k : ℕ} (a : State k) (s : ℕ) : Prop :=
  OriginalAttains a s ∧ ∀t,t<s → ¬OriginalAttains a t

theorem original_exact_two {k : ℕ} {a : State k} (ha : Positive a)
    (hn : ¬ ∃b,Reach a b ∧ Fair b) (hu : Attains a 2) :
    OriginalMinimumSpread a 2 := by
  rcases hu with ⟨b,hr,hb⟩
  refine ⟨⟨b,reach_is_original ha hr,hb⟩,?_⟩
  intro t ht
  rintro ⟨c,hrc,hc⟩
  have hcf : Fair c := spread_mono hc (by omega)
  exact hn ((fair_reachability_same ha).mp ⟨c,hrc,hcf⟩)

theorem original_move_preserves_divisor {k : ℕ} {a b : State k} {g : ℕ}
    (ha : ∀i,g∣a i) (h : OriginalMove a b) : ∀i,g∣b i := by
  rcases h with ⟨i,j,hij,hpos,hle,rfl⟩
  intro t
  dsimp only
  split
  · exact Nat.dvd_mul_left_of_dvd (ha i) 2
  · split
    · exact Nat.dvd_sub (ha j) (ha i)
    · exact ha t

theorem original_reach_preserves_divisor {k : ℕ} {a b : State k} {g : ℕ}
    (ha : ∀i,g∣a i) (h : OriginalReach a b) : ∀i,g∣b i := by
  induction h with
  | refl => exact ha
  | tail _ hm ih => exact original_move_preserves_divisor ih hm

theorem original_move_scale {k : ℕ} {a b : State k} {g : ℕ}
    (hg : 0<g) (h : OriginalMove a b) : OriginalMove (Scale g a) (Scale g b) := by
  rcases h with ⟨i,j,hij,hpos,hle,rfl⟩
  refine ⟨i,j,hij,Nat.mul_pos hg hpos,Nat.mul_le_mul_left g hle,?_⟩
  funext t
  simp only [Scale]
  by_cases hti : t=i
  · simp [hti,Nat.mul_assoc,Nat.mul_comm]
  · by_cases htj : t=j
    · simp [htj,Ne.symm hij,Nat.mul_sub_left_distrib]
    · simp [hti,htj]

theorem original_reach_scale {k : ℕ} {a b : State k} {g : ℕ}
    (hg : 0<g) (h : OriginalReach a b) : OriginalReach (Scale g a) (Scale g b) := by
  induction h with
  | refl => exact OriginalReach.refl _
  | tail _ hm ih => exact OriginalReach.tail ih (original_move_scale hg hm)

theorem original_move_unscale {k : ℕ} {a b : State k} {g : ℕ} (hg : 0<g)
    (h : OriginalMove (Scale g a) (Scale g b)) : OriginalMove a b := by
  rcases h with ⟨i,j,hij,hpos,hle,heq⟩
  have hipos : 0<a i := by
    by_contra hn
    have hi0 : a i=0 := by omega
    simp only [Scale,hi0,Nat.mul_zero] at hpos
    omega
  refine ⟨i,j,hij,hipos,Nat.le_of_mul_le_mul_left hle hg,?_⟩
  funext t
  apply Nat.eq_of_mul_eq_mul_left hg
  have ht := congrArg (fun f : State k => f t) heq
  dsimp only [Scale] at ht ⊢
  by_cases hti : t=i
  · simpa [hti,Nat.mul_assoc,Nat.mul_comm] using ht
  · by_cases htj : t=j
    · simpa [htj,Ne.symm hij,Nat.mul_sub_left_distrib] using ht
    · simpa [hti,htj] using ht

theorem original_reach_quotient {k : ℕ} {g : ℕ} {a b : State k} (hg : 0<g)
    (ha : ∀i,g∣a i) (hr : OriginalReach a b) :
    OriginalReach (Quotient g a) (Quotient g b) := by
  induction hr with
  | refl => exact OriginalReach.refl _
  | @tail b c hr hm ih =>
    have hb := original_reach_preserves_divisor ha hr
    have hc := original_move_preserves_divisor hb hm
    have hm' : OriginalMove (Scale g (Quotient g b)) (Scale g (Quotient g c)) := by
      simpa only [scale_quotient hb,scale_quotient hc] using hm
    exact OriginalReach.tail ih (original_move_unscale hg hm')

theorem original_minimum_scale {k : ℕ} {a : State k} {g s : ℕ}
    (hg : 0<g) (hmin : OriginalMinimumSpread a s) :
    OriginalMinimumSpread (Scale g a) (g*s) := by
  rcases hmin.1 with ⟨b,hr,hb⟩
  refine ⟨⟨Scale g b,original_reach_scale hg hr,(spread_scale_iff hg).mpr hb⟩,?_⟩
  intro t ht
  rintro ⟨c,hrc,hc⟩
  have hs : 0<s := by
    by_contra hn
    have hs0 : s=0 := by omega
    rw [hs0,Nat.mul_zero] at ht
    omega
  have hd : ∀i,g∣Scale g a i := fun i => Nat.dvd_mul_right g (a i)
  have hdc := original_reach_preserves_divisor hd hrc
  have hq := original_reach_quotient hg hd hrc
  have hq' : OriginalReach a (Quotient g c) := by
    simpa only [quotient_scale g a hg] using hq
  have hc' : SpreadBound (Scale g (Quotient g c)) t := by
    simpa only [scale_quotient hdc] using hc
  exact hmin.2 (s-1) (by omega) ⟨Quotient g c,hq',spread_scaled_below hg hs ht hc'⟩

/-- A normalized witness of spread at most two gives the optimum 2g if fairness fails. -/
theorem original_scaled_exact_two {k : ℕ} {a : State k} {g : ℕ}
    (hg : 0<g) (ha : Positive a) (hn : ¬ ∃b,Reach a b ∧ Fair b)
    (hu : Attains a 2) : OriginalMinimumSpread (Scale g a) (2*g) := by
  simpa only [Nat.mul_comm g 2] using original_minimum_scale hg (original_exact_two ha hn hu)

end CupSpread

#print axioms CupSpread.original_move_zero
#print axioms CupSpread.original_move_backwards_positive
#print axioms CupSpread.original_move_to_positive_strict
#print axioms CupSpread.original_reach_to_positive_strict
#print axioms CupSpread.fair_reachability_same
#print axioms CupSpread.OriginalAttains
#print axioms CupSpread.OriginalMinimumSpread
#print axioms CupSpread.original_exact_two
#print axioms CupSpread.original_move_preserves_divisor
#print axioms CupSpread.original_reach_preserves_divisor
#print axioms CupSpread.original_move_scale
#print axioms CupSpread.original_reach_scale
#print axioms CupSpread.original_move_unscale
#print axioms CupSpread.original_reach_quotient
#print axioms CupSpread.original_minimum_scale
#print axioms CupSpread.original_scaled_exact_two
