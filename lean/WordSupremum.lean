import WordFinite
import WordBounds
import WordRelabel

/-!
Open Problem 2, Foster–Saarela–Vanhatalo, arXiv:2506.04091v2, §4 p. 25.
The only construction hypothesis is WordsLower.Goal d, for the single size d+1.
-/
namespace WordSupremum
open WordsUpper
variable {α β : Type} {d r t : ℕ}

/-- Approach the endpoint from below by (2dt - 1)/t. -/
theorem approximate (hd : 0 < d) {x : ℝ} (hx : x < 2 * (d : ℝ)) :
    ∃ r t : ℕ, 0 < t ∧ r < 2*d*t ∧ x < (r : ℝ)/t := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
  let t := n+1
  have ht : 0 < t := Nat.succ_pos _
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hp : 0 < 2*d*t := Nat.mul_pos (Nat.mul_pos (by decide) hd) ht
  refine ⟨2*d*t-1,t,ht,by omega,?_⟩
  have he : (1 : ℝ)/t < 2*d-x := by simpa [t] using hn
  rw [lt_div_iff₀ tp,Nat.cast_sub hp,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith [(div_lt_iff₀ tp).mp he]

variable [Fintype α] [Finite β]

theorem ratio_of_certificate {w : ℕ → α} {h : α → List β} {v : ℕ → β} {a b c e : ℕ}
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hu : WordsLower.Upper w a b) (hl : WordsLower.Lower v c e)
    (ht : 0 < t) (hr : r*a*e < t*c*b) :
    FiniteACE w ∧ (r : ℝ)/t < ACEI β w / ACE w := by
  obtain ⟨hw,hwle⟩ := (upper_certificate hu.1).mp hu
  have hv := finiteACE_iff.mpr (ace_image inj im (finiteACE_iff.mp hw)).1
  have hm : ACE v ∈ mappedValues β w := by
    rw [mappedValues_eq β hw]
    exact ⟨h,v,inj,im,ACE_eq hv⟩
  have hle : (c : ℝ)/e ≤ ACEI β w :=
    (lower_le hv hl).trans (le_csSup (mappedValues_bounded β hw) hm)
  have pos : 0 < ACE w := by
    rw [ACE_eq hw]
    exact zero_lt_one.trans_le (ace_ge_one (finiteACE_iff.mp hw))
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨hw,(div_lt_div_iff₀ tp pos).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left hwle (Nat.cast_nonneg r)).trans_lt
    (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hle tp.le))
  rw [mul_div_assoc',div_mul_eq_mul_div,mul_comm (c : ℝ),
    div_lt_div_iff₀ (by exact_mod_cast hu.1 : (0 : ℝ) < b)
      (by exact_mod_cast hl.1 : (0 : ℝ) < e)]
  exact_mod_cast hr

theorem ratio_upper {x : ℝ} (hx : x ∈ ratios α β) :
    x ≤ 2 * ((Fintype.card α - 1 : ℕ) : ℝ) := by
  rw [ratios_eq] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  have ha := ace_ge_one hw
  have hf := Nat.floor_le (le_trans zero_le_one ha)
  rw [div_le_iff₀ (zero_lt_one.trans_le ha)]
  refine (mapped_bound β hw).trans ?_
  rw [mul_comm (2 : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

variable [Nontrivial α] [Nontrivial β]

theorem cofinal (card : Fintype.card α = d+1) (goal : WordsLower.Goal d)
    {x : ℝ} (hx : x < 2 * (d : ℝ)) :
    ∃ y ∈ ratios α β, x < y := by
  have hd := Fintype.one_lt_card (α := α)
  obtain ⟨r,t,ht,hr,hx'⟩ := approximate (d := d) (by omega) hx
  obtain ⟨w,h,v,a,b,c,e,inj,im,hu,hl,h⟩ := transport (δ := β) card goal hr
  obtain ⟨hw,lt⟩ := ratio_of_certificate inj im hu hl ht h
  exact ⟨_,⟨w,hw,rfl⟩,hx'.trans lt⟩

/-- Every inner supremum is nonempty and is a least upper bound. -/
theorem inner_supremum (card : Fintype.card α = d+1) (goal : WordsLower.Goal d)
    {w : ℕ → α} (hw : FiniteACE w) :
    (mappedValues β w).Nonempty ∧ IsLUB (mappedValues β w) (ACEI β w) := by
  have hd := Fintype.one_lt_card (α := α)
  obtain ⟨_,h,_,_,_,_,_,inj,_⟩ := transport (δ := β) (r := 0) (t := 1) card goal (by omega)
  let f : InjHom α β := ⟨morphismEquiv h,(inj_iff h).mpr inj⟩
  exact ⟨⟨_,f,rfl⟩,ACEI_lub hw f⟩

/-- A nonempty outer set, with the sharp least upper bound. -/
theorem sharp (card : Fintype.card α = d+1) (goal : WordsLower.Goal d) :
    (ratios α β).Nonempty ∧ IsLUB (ratios α β) (2 * (d : ℝ)) := by
  obtain ⟨y,hy,_⟩ := cofinal (β := β) card goal (x := 2 * (d : ℝ)-1) (by linarith)
  refine ⟨⟨_,hy⟩,fun x hx => ?_,?_⟩
  · simpa only [card,Nat.add_sub_cancel] using ratio_upper hx
  · intro x hx
    by_contra! lt
    obtain ⟨z,hz,hxz⟩ := cofinal (β := β) card goal lt
    exact hxz.not_ge (hx hz)

/-- The extended-real formulation of Problem 2, including the real-domain restriction. -/
theorem problem_two (card : Fintype.card α = d+1) (goal : WordsLower.Goal d) :
    (paperRatios α β).Nonempty ∧
    IsLUB (paperRatios α β) (2 * (Fintype.card α : ℝ) - 2) ∧
    sSup (paperRatios α β) = 2 * (Fintype.card α : ℝ) - 2 := by
  rw [paperRatios_eq,show 2 * (Fintype.card α : ℝ) - 2 = 2 * (d : ℝ) by
    rw [card,Nat.cast_add,Nat.cast_one]; ring]
  obtain ⟨hne,lub⟩ := sharp (β := β) card goal
  exact ⟨hne,lub,lub.csSup_eq hne⟩

theorem F_exact (card : Fintype.card α = d+1) (goal : WordsLower.Goal d) :
    WordSupremum.F α β = 2 * (Fintype.card α : ℝ) - 2 := by
  have he := (problem_two (β := β) card goal).2.2
  rw [paperRatios_eq] at he
  exact he

theorem upper_F_exact (card : Fintype.card α = d+1) (goal : WordsLower.Goal d) :
    WordsUpper.F α β = 2 * (Fintype.card α : ℝ) - 2 := by
  rw [← F_eq, F_exact card goal]

theorem exact_for_alphabets (α β : Type) [Fintype α] [Nontrivial α] [Finite β] [Nontrivial β]
    (goal : WordsLower.Goal (Fintype.card α - 1)) :
    WordSupremum.F α β = 2 * (Fintype.card α : ℝ) - 2 :=
  F_exact (by have := Fintype.one_lt_card (α := α); omega) goal

#print axioms inner_supremum
#print axioms problem_two
#print axioms F_exact
#print axioms upper_F_exact
#print axioms exact_for_alphabets
end WordSupremum
