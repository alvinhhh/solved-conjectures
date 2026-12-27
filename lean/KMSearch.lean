import KMBisect
import Mathlib.Data.Fintype.EquivFin

/-!
# A rational scale in the retained interval

We encode rationality by an integral numerator and denominator for
each weight. A single parameter P bounds the numerators. When the
interval has length less than 1/P² there is at most one interior
jump. A strictly positive value persists on an interval to its right.
-/

namespace IntegerRounding

open Finset

variable {I : Type*}

def SmallNumerators (w : I → ℝ) (P : ℝ) : Prop :=
  ∀ i, ∃ p d : ℤ, 0 < p ∧ 0 < d ∧ (p : ℝ) ≤ P ∧ w i * d = p

def Jump (w : I → ℝ) (x : ℝ) : Prop :=
  ∃ i, ∃ k : ℤ, x * w i = k

private theorem jump_rat {w : I → ℝ} {P x : ℝ}
    (num : SmallNumerators w P) (hx : Jump w x) :
    ∃ a m : ℤ, 0 < (m : ℝ) ∧ (m : ℝ) ≤ P ∧ x*m = a := by
  obtain ⟨i,k,h⟩ := hx
  obtain ⟨p,d,hp,_,hle,he⟩ := num i
  refine ⟨k*d, p, by exact_mod_cast hp, hle, ?_⟩
  calc
    x*(p : ℝ) = x*(w i*d) := by rw [he]
    _ = ((k*d : ℤ) : ℝ) := by rw [← mul_assoc, h, Int.cast_mul]

theorem jump_separation {w : I → ℝ} {P x y : ℝ}
    (num : SmallNumerators w P) (hx : Jump w x) (hy : Jump w y) (hlt : x < y) :
    1 ≤ (y-x)*P^2 := by
  obtain ⟨a,m,hm,hm',he⟩ := jump_rat num hx
  obtain ⟨b,n,hn,hn',hf⟩ := jump_rat num hy
  have hdet : (y-x)*((m : ℝ)*n) = ((b*m - a*n : ℤ) : ℝ) := by
    push_cast
    rw [← he, ← hf]
    ring
  have hp : 0 < b*m - a*n := by
    have h := mul_pos (sub_pos.mpr hlt) (mul_pos hm hn)
    rw [hdet] at h
    exact_mod_cast h
  calc
    1 ≤ ((b*m - a*n : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ b*m - a*n by omega)
    _ = (y-x)*((m : ℝ)*n) := hdet.symm
    _ ≤ (y-x)*P^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hm' hn' hn.le (hm.le.trans hm'))
        (sub_nonneg.mpr hlt.le)

private theorem next_jump {w : I → ℝ} {s r : ℝ} (hw : ∀ i, 1 ≤ w i)
    (hc : ¬ Clear w s r) : ∃ x, s < x ∧ x < r ∧ Jump w x := by
  unfold Clear at hc
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have hp : 0 < w i := by linarith [hw i]
  refine ⟨((⌊s*w i⌋ : ℝ)+1)/w i, (lt_div_iff₀ hp).mpr (Int.lt_floor_add_one _),
    (div_lt_iff₀ hp).mpr (lt_of_not_ge hi), i, ⌊s*w i⌋+1, ?_⟩
  rw [div_mul_cancel₀ _ hp.ne', Int.cast_add, Int.cast_one]

theorem split_jump {w : I → ℝ} {P s r : ℝ} (hw : ∀ i, 1 ≤ w i)
    (num : SmallNumerators w P) (short : (r-s)*P^2 < 1) :
    Clear w s r ∨ ∃ x, s < x ∧ x < r ∧ Jump w x ∧ Clear w s x ∧ Clear w x r := by
  by_cases hc : Clear w s r
  · exact Or.inl hc
  obtain ⟨x,hs,hr,hj⟩ := next_jump hw hc
  refine Or.inr ⟨x,hs,hr,hj,?_,?_⟩
  · by_contra h
    obtain ⟨y,hs',hy,hj'⟩ := next_jump hw h
    exact (not_lt.mpr (jump_separation num hj' hj hy))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : x-y ≤ r-s)
        (sq_nonneg P)) short)
  · by_contra h
    obtain ⟨y,hy,hr',hj'⟩ := next_jump hw h
    exact (not_lt.mpr (jump_separation num hj hj' hy))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : y-x ≤ r-s)
        (sq_nonneg P)) short)

variable [Fintype I]

theorem witness_endpoint {w : I → ℝ} {P s r : ℝ} (hw : ∀ i, 1 ≤ w i)
    (hn : 1 < ∑ i, w i) (num : SmallNumerators w P) (hsr : s < r)
    (short : (r-s)*P^2 < 1) (hg : potential w s ≤ potential w r) :
    0 < gain w s ∨ ∃ x, s < x ∧ x < r ∧ Jump w x ∧ 0 < gain w x := by
  rcases split_jump hw num short with h|⟨x,hx,hy,hj,hl,hr⟩
  · exact Or.inl (left_positive w hw hn s r hsr h hg)
  rcases le_total (potential w s) (potential w x) with hu|hu
  · exact Or.inl (left_positive w hw hn s x hx hl hu)
  · exact Or.inr ⟨x,hx,hy,hj,left_positive w hw hn x r hy hr (hu.trans hg)⟩

theorem move_right {w : I → ℝ} {s t : ℝ} (hw : ∀ i, 1 ≤ w i)
    (hst : s < t) (near : (t-s)*(∑ i, w i) < gain w s) :
    0 < gain w t := by
  have term (i : I) :
      t*w i - (⌊t*w i⌋ : ℝ) ≤ (s*w i - ⌊s*w i⌋) + (t-s)*w i := by
    have hm := Int.floor_mono (mul_le_mul_of_nonneg_right hst.le
      (show 0 ≤ w i by linarith [hw i]))
    have h : (⌊s*w i⌋ : ℝ) ≤ (⌊t*w i⌋ : ℝ) := by exact_mod_cast hm
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_add_distrib, ← mul_sum] at hs
  unfold gain at near ⊢
  linarith

private theorem rational_after {w : I → ℝ} {s r : ℝ} (hw : ∀ i, 1 ≤ w i)
    (hn : 1 < ∑ i, w i) (hsr : s < r) (h : 0 < gain w s) :
    ∃ t : ℚ, s < (t : ℝ) ∧ (t : ℝ) < r ∧ 0 < gain w t := by
  have hp : 0 < ∑ i, w i := by linarith
  have hlt : s < min r (s+gain w s/(∑ i, w i)) :=
    lt_min hsr (lt_add_of_pos_right _ (div_pos h hp))
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hlt
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  exact ⟨t,ht,ht₁,move_right hw ht
    ((lt_div_iff₀ hp).mp (show (t : ℝ)-s < gain w s/(∑ i, w i) by linarith))⟩

/-- Given the stated numerator bound, the specified finite search puts
a rational successful floor scale strictly inside the final interval. -/
theorem rational_in_search (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hn : 2 ≤ Fintype.card I) (P : ℝ) (num : SmallNumerators w P)
    (a b : ℝ) (ha : a = (1-rad)*Fintype.card I - rad)
    (hb : b = (1-rad)*Fintype.card I + rad)
    (k : ℕ) (depth : P^2 ≤ 2^k) :
    let z := search (potential w) a b k
    ∃ t : ℚ, a ≤ z.1 ∧ z.1 < (t : ℝ) ∧ (t : ℝ) < z.2 ∧ z.2 ≤ b ∧ 0 < gain w t := by
  obtain ⟨hd,he,_⟩ := rad_spec
  have hab : a < b := by linarith
  have htotal : 1 < ∑ i, w i := by
    have hs := sum_le_sum (s := univ) (fun i _ => hw i)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
    have hh : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
    linarith
  let z := search (potential w) a b k
  obtain ⟨left,mid,right,hg,hlen⟩ :=
    search_spec _ a b hab (initial w hw a b ha hb) k
  have short : (z.2-z.1)*P^2 < 1 := by
    have hstep := mul_le_mul_of_nonneg_left depth (sub_nonneg.mpr mid.le)
    have heq : (z.2-z.1)*2^k = b-a :=
      (eq_div_iff (show (2:ℝ)^k ≠ 0 from pow_ne_zero _ (by norm_num))).mp hlen
    exact lt_of_le_of_lt hstep (by change (z.2-z.1)*2^k < 1; rw [heq]; linarith)
  rcases witness_endpoint hw htotal num mid short hg with hs|⟨x,hxs,hxr,_,hx⟩
  · obtain ⟨t,ht,ht',hpos⟩ := rational_after hw htotal mid hs
    exact ⟨t,left,ht,ht',right,hpos⟩
  · obtain ⟨t,ht,ht',hpos⟩ := rational_after hw htotal hxr hx
    exact ⟨t,left,hxs.trans ht,ht',right,hpos⟩

/-- Conditional only on the input conditions, without any sign or
certificate assumptions on the desired floor representation. -/
theorem exact_floor_scale (w : I → ℝ) (q : ℝ) (hw : ∀ i, 1 ≤ w i) (hq : 1 ≤ q)
    (hn : 1 ≤ Fintype.card I) (P : ℝ) (num : SmallNumerators w P)
    (a b : ℝ) (ha : a = (1-rad)*Fintype.card I - rad)
    (hb : b = (1-rad)*Fintype.card I + rad) :
    ∃ t : ℚ, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b ∧
      Separates q w (⌊(t : ℝ)*(q-1)⌋+1) (fun i => ⌊(t : ℝ)*w i⌋) ∧
      (((⌊(t : ℝ)*(q-1)⌋+1 : ℤ) : ℝ) ≤ b*q) ∧
      ∀ i, (⌊(t : ℝ)*w i⌋ : ℝ) ≤ b*w i := by
  obtain ⟨hd,he,_⟩ := rad_spec
  have hcard : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hbone : 1 ≤ b := by
    linarith [mul_nonneg (sub_nonneg.mpr hcard) (show 0 ≤ 1-rad by linarith)]
  have hgood : ∃ t : ℚ, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b ∧ 0 < gain w t := by
    by_cases hsingle : Fintype.card I = 1
    · have ha' : a ≤ 1 := by rw [hsingle] at ha; push_cast at ha; linarith
      obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hsingle
      have huniv : (univ : Finset I) = {i} := by
        ext j
        simp [hi j]
      refine ⟨1, by simpa using ha', by simpa using hbone, ?_⟩
      unfold gain
      rw [huniv, sum_singleton, Rat.cast_one, one_mul]
      linarith [Int.lt_floor_add_one (w i)]
    · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (P^2) (show (1:ℝ) < 2 by norm_num)
      obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ :=
        rational_in_search w hw (by omega) P num a b ha hb k hk.le
      exact ⟨t,h₁.trans h₂.le,h₃.le.trans h₄,h₅⟩
  obtain ⟨t,ht,ht',hg⟩ := hgood
  refine ⟨t,ht,ht',floor_rule q t w hq hw (sub_pos.mp hg),?_,?_⟩
  · push_cast
    have hmul := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hq)
    linarith [Int.floor_le ((t : ℝ)*(q-1))]
  · intro i
    exact (Int.floor_le _).trans
      (mul_le_mul_of_nonneg_right ht' (by linarith [hw i]))

end IntegerRounding

#print axioms IntegerRounding.jump_separation
#print axioms IntegerRounding.split_jump
#print axioms IntegerRounding.witness_endpoint
#print axioms IntegerRounding.move_right
#print axioms IntegerRounding.rational_in_search
#print axioms IntegerRounding.exact_floor_scale
