import BettiBasic
import Mathlib.Basic.Real.Basic

/-! The two bottlenecks on the complete factorization graph. -/
noncomputable section
namespace BettiGap

/-- Subtract the common length after measuring each vector. -/
def weak (L : Vec → ℝ) (x y : Vec) : ℝ :=
  max (L x - L (common x y)) (L y - L (common x y))

/-- Remove the common coordinates before measuring each vector. -/
def strong (L : Vec → ℝ) (x y : Vec) : ℝ :=
  max (L (residual x (common x y))) (L (residual y (common x y)))

def AtMost (g : Vec) (x : Nat) (w : Vec → Vec → ℝ) (t : ℝ) : Prop :=
  Connected g x (fun u v => w u v ≤ t)

/-- Least threshold for connectivity. Equal-weight edges can be removed in
any order without changing the weight at which the graph disconnects. -/
def Degree (g : Vec) (x : Nat) (w : Vec → Vec → ℝ) (d : ℝ) : Prop :=
  AtMost g x w d ∧ ∀ t, AtMost g x w t → d ≤ t

theorem degree_unique {g : Vec} {x : Nat} {w : Vec → Vec → ℝ} {a b : ℝ}
    (ha : Degree g x w a) (hb : Degree g x w b) : a = b :=
  le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

private theorem common_swap (x y : Vec) : common x y = common y x := by
  simp only [common, min_comm]

private theorem weak_swap (L : Vec → ℝ) (x y : Vec) : weak L x y = weak L y x := by
  unfold weak
  rw [common_swap x y, max_comm]

private theorem strong_swap (L : Vec → ℝ) (x y : Vec) : strong L x y = strong L y x := by
  unfold strong
  rw [common_swap x y, max_comm]

/-- The entries of the length function needed on this fiber and its residuals. -/
structure Values (L : Vec → ℝ) (h a b t : ℝ) : Prop where
  zero : L ⟨0,0,0,0⟩ = 0
  oneA : L ⟨1,0,0,0⟩ = 1
  oneB : L ⟨0,1,0,0⟩ = 1
  twoB : L ⟨0,2,0,0⟩ = h
  twoC : L ⟨0,0,2,0⟩ = h
  twoD : L D = h
  threeA : L ⟨3,0,0,0⟩ = a
  atA : L A = a
  atB : L B = t
  atC : L C = b
  mixed : L ⟨2,1,0,0⟩ = b

private theorem incident {w : Vec → Vec → ℝ} {t d : ℝ} (hs : ∀ i j, w i j = w j i)
    (hc : AtMost gens 18 w t) (u v : Vec)
    (hu : value gens u = 18) (hv : value gens v = 18) (hne : u ≠ v)
    (hb : ∀ z, value gens z = 18 → u ≠ z → d ≤ w u z) : d ≤ t := by
  by_contra h
  have he : ∀ i j, value gens i = 18 → value gens j = 18 →
      w i j ≤ t → (i = u ↔ j = u) := by
    intro i j hi hj he
    constructor
    · rintro rfl
      by_contra hne'
      exact h ((hb j hj (Ne.symm hne')).trans he)
    · rintro rfl
      by_contra hne'
      rw [hs] at he
      exact h ((hb i hi (Ne.symm hne')).trans he)
  exact hne ((path_cut (· = u) he (hc u v hu hv)).mp rfl).symm

variable {L : Vec → ℝ} {h a b t : ℝ}

theorem weak_degree (v : Values L h a b t) (ha : h ≤ a) (hb : h ≤ b)
    (hat : a ≤ t) (hbt : b ≤ t) (hta : t ≤ a + 1) (htb : t ≤ b + 1) :
    Degree gens 18 (weak L) (min a b) := by
  have ad : weak L A D = a := by
    change max (L A - L ⟨0,0,0,0⟩) (L D - L ⟨0,0,0,0⟩) = _
    rw [v.atA, v.zero, v.twoD, sub_zero, sub_zero, max_eq_left ha]
  have cd : weak L C D = b := by
    change max (L C - L ⟨0,0,0,0⟩) (L D - L ⟨0,0,0,0⟩) = _
    rw [v.atC, v.zero, v.twoD, sub_zero, sub_zero, max_eq_left hb]
  have ht : t - 1 ≤ min a b := le_min (sub_le_iff_le_add.mpr hta) (sub_le_iff_le_add.mpr htb)
  constructor
  · apply via_chain
    · change max (L A - L ⟨0,1,0,0⟩) (L B - L ⟨0,1,0,0⟩) ≤ _
      rw [v.atA, v.atB, v.oneB]
      exact max_le (sub_le_iff_le_add.mpr (hat.trans (sub_le_iff_le_add.mp ht))) ht
    · change max (L B - L ⟨1,0,0,0⟩) (L C - L ⟨1,0,0,0⟩) ≤ _
      rw [v.atB, v.atC, v.oneA]
      exact max_le ht (sub_le_iff_le_add.mpr (hbt.trans (sub_le_iff_le_add.mp ht)))
    · rw [ad, cd]
      rcases le_total a b with he|he
      · exact .inl (le_min le_rfl he)
      · exact .inr (le_min he le_rfl)
  · intro k hc
    apply incident (weak_swap L) hc D A rfl rfl (by decide)
    intro z hz hz'
    rw [weak_swap]
    rcases (fiber z).mp hz with rfl|rfl|rfl|rfl
    · rw [ad]; exact min_le_left _ _
    · change min a b ≤ max (L B - L ⟨0,0,0,0⟩) (L D - L ⟨0,0,0,0⟩)
      rw [v.atB, v.zero, sub_zero]
      exact le_max_of_le_left ((min_le_left _ _).trans hat)
    · rw [cd]; exact min_le_right _ _
    · exact (hz' rfl).elim

theorem strong_degree (v : Values L h a b t) (ha : h ≤ a) (hb : h ≤ b) :
    Degree gens 18 (strong L) (max a b) := by
  have ab : strong L A B = a := by
    change max (L ⟨0,2,0,0⟩) (L ⟨3,0,0,0⟩) = a
    rw [v.twoB, v.threeA, max_eq_right ha]
  have bc : strong L B C = b := by
    change max (L ⟨2,1,0,0⟩) (L ⟨0,0,2,0⟩) = b
    rw [v.mixed, v.twoC, max_eq_left hb]
  have ad : strong L A D = a := by
    change max (L A) (L D) = _
    rw [v.atA, v.twoD, max_eq_left ha]
  have ac : strong L A C = max a b := by
    change max (L A) (L C) = _
    rw [v.atA, v.atC]
  have cd : strong L C D = b := by
    change max (L C) (L D) = _
    rw [v.atC, v.twoD, max_eq_left hb]
  constructor
  · apply via_chain
    · exact ab.le.trans (le_max_left _ _)
    · exact bc.le.trans (le_max_right _ _)
    · exact .inl (ad.le.trans (le_max_left _ _))
  · intro k hc
    apply max_le
    · apply incident (strong_swap L) hc A D rfl rfl (by decide)
      intro z hz hz'
      rcases (fiber z).mp hz with rfl|rfl|rfl|rfl
      · exact (hz' rfl).elim
      · exact ab.ge
      · rw [ac]; exact le_max_left _ _
      · exact ad.ge
    · apply incident (strong_swap L) hc C D rfl rfl (by decide)
      intro z hz hz'
      rcases (fiber z).mp hz with rfl|rfl|rfl|rfl
      · rw [strong_swap, ac]; exact le_max_right _ _
      · rw [strong_swap, bc]
      · exact (hz' rfl).elim
      · exact cd.ge

end BettiGap
