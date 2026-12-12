import WordUpper
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace WordsUpper
variable {α β : Type} {w : ℕ → α} {h : α → List β} {v : ℕ → β}

/-- Strict eventual bounds for exponents of factors, by total factor length.
All positive periods are allowed, so the least period supplies the largest
exponent for each factor. -/
def thresholds (w : ℕ → α) : Set ℝ :=
  {x | ∃ N : ℕ, ∀ s p m, 0 < p → N ≤ p+m → Match w s p m →
    ((p+m : ℕ) : ℝ) < x*p}

/-- Limsup in the infimum-of-eventual-bounds formulation.
Only used on streams with nonempty thresholds. -/
noncomputable def ace (w : ℕ → α) := sInf (thresholds w)

theorem one_lower (w : ℕ → α) : (1 : ℝ) ∈ lowerBounds (thresholds w) := by
  rintro x ⟨N,h⟩
  have e := h 0 (N+1) 0 (by omega) (by omega) (by intro i hi; omega)
  rw [Nat.add_zero] at e
  have hp : (0 : ℝ) < ↑(N+1) := by exact_mod_cast Nat.succ_pos N
  exact le_of_lt (lt_of_mul_lt_mul_right (by simpa only [one_mul] using e) hp.le)

theorem ace_ge_one (hw : (thresholds w).Nonempty) : 1 ≤ ace w :=
  le_csInf hw (one_lower w)

theorem strict_input (hw : (thresholds w).Nonempty) : Below w (⌊ace w⌋₊+1) := by
  have hlt : ace w < ((⌊ace w⌋₊+1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one (ace w)
  obtain ⟨x,⟨N,hx⟩,lt⟩ := exists_lt_of_csInf_lt hw hlt
  refine ⟨N,fun s p m hp hl per => ?_⟩
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  have h := (hx s p m hp hl per).trans (mul_lt_mul_of_pos_right lt pp)
  exact_mod_cast h

theorem real_output {B : ℕ} (hu : Upper v B 1) :
    (thresholds v).Nonempty ∧ ace v ≤ B := by
  have ev (x : ℝ) (hx : (B : ℝ) < x) : x ∈ thresholds v := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    let k := n+1
    have hk : 0 < k := Nat.succ_pos n
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hlt : (1 : ℝ) / k < x-B := by simpa [k] using hn
    have he := (div_lt_iff₀ hk').mp hlt
    obtain ⟨N,hN⟩ := hu.2 k hk
    refine ⟨N,fun s p m hp hl per => ?_⟩
    have hb := hN s p m hp hl per
    rw [Nat.one_mul] at hb
    have hr : (k : ℝ) * ↑(p+m : ℕ) ≤ ((B : ℝ)*k+1)*p := by exact_mod_cast hb
    have pp : (0 : ℝ) < p := by exact_mod_cast hp
    have hs : (B : ℝ)*k+1 < k*x := by linarith
    apply lt_of_mul_lt_mul_left _ hk'.le
    rw [← mul_assoc]
    exact hr.trans_lt (mul_lt_mul_of_pos_right hs pp)
  have ne : (thresholds v).Nonempty := ⟨B+1,ev _ (by linarith)⟩
  refine ⟨ne,?_⟩
  by_contra! bad
  obtain ⟨x,hx,hu⟩ := exists_between bad
  exact (not_le_of_gt hu) (csInf_le ⟨1,one_lower v⟩ (ev x hx))

theorem ace_image [Fintype α] [Finite β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hw : (thresholds w).Nonempty) :
    (thresholds v).Nonempty ∧
    ace v ≤ ((Fintype.card α-1 : ℕ) : ℝ) * ((⌊ace w⌋₊ : ℝ)+1) := by
  let _ := Fintype.ofFinite β
  let _ := LinearOrder.lift' (Fintype.equivFin β) (Fintype.equivFin β).injective
  simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
    real_output (upper inj im (Nat.succ_pos _) (strict_input hw))

noncomputable def mapped (β : Type) (w : ℕ → α) : ℝ :=
  sSup {x | ∃ (h : α → List β) (v : ℕ → β),
    Function.Injective (List.flatMap h) ∧ Image h w v ∧ x = ace v}

noncomputable def F (α β : Type) : ℝ :=
  sSup {x | ∃ w : ℕ → α, (thresholds w).Nonempty ∧ x = mapped β w / ace w}

theorem mapped_bound [Fintype α] (β : Type) [Finite β] (hw : (thresholds w).Nonempty) :
    mapped β w ≤ ((Fintype.card α-1 : ℕ) : ℝ) * ((⌊ace w⌋₊ : ℝ)+1) := by
  apply Real.sSup_le
  · rintro _ ⟨h,v,inj,im,rfl⟩
    exact (ace_image inj im hw).2
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

theorem F_upper (α β : Type) [Fintype α] [Finite β] :
    F α β ≤ 2 * ((Fintype.card α - 1 : ℕ) : ℝ) := by
  apply Real.sSup_le
  · rintro _ ⟨w,hw,rfl⟩
    have ha := ace_ge_one hw
    have hf := Nat.floor_le (le_trans zero_le_one ha)
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one ha)]
    refine (mapped_bound β hw).trans ?_
    rw [mul_comm (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact mul_nonneg (by linarith) (Nat.cast_nonneg _)

#print axioms ace_image
#print axioms mapped_bound
#print axioms F_upper
end WordsUpper
