import PowersCore

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

variable {V H : ℝ → ℝ} {a b h : ℝ}

private theorem before (hv : StrictMono V) (hh : 0 < h) (hab : a ≤ b)
    (up : ∀ u v w, u < v → v < w → w ≤ b+h → chord V H u v ≤ chord V H v w) :
    chord V H a (a+h) ≤ chord V H b (b+h) := by
  rcases hab.eq_or_lt with e|ab
  · exact e ▸ le_rfl
  have s := add_lt_add_left ab h
  have ah : a < a+h := by linarith
  have bh : b < b+h := by linarith
  exact ((split_chord hv ah s).1.mpr (up _ _ _ ah s le_rfl)).trans
    ((split_chord hv ab bh).2.1.mpr (up _ _ _ ab bh le_rfl))

private theorem after (hv : StrictMono V) (hh : 0 < h) (hab : a ≤ b)
    (down : ∀ u v w, u < v → v < w → a ≤ u → chord V H v w ≤ chord V H u v) :
    chord V H b (b+h) ≤ chord V H a (a+h) := by
  rcases hab.eq_or_lt with e|ab
  · exact e ▸ le_rfl
  have s := add_lt_add_left ab h
  have ah : a < a+h := by linarith
  have bh : b < b+h := by linarith
  exact ((split_chord hv ab bh).2.2.2.mpr (down _ _ _ ab bh le_rfl)).trans
    ((split_chord hv ah s).2.2.1.mpr (down _ _ _ ah s le_rfl))

/-- While the window contains the mode, its mass is concave in the starting
coordinate. Its length in the same coordinate is positive and affine. -/
private theorem straddle {r x y z : ℝ} (hr : r ≠ 0) (hh : 0 < h)
    (xy : x < y) (yz : y < z)
    (hl : chord (axis r) H x y ≤ chord (axis r) H y z)
    (hu : chord (axis r) H (y+h) (z+h) ≤ chord (axis r) H (x+h) (y+h)) :
    chord (axis r) H x (x+h) ≤ chord (axis r) H y (y+h) ∨
      chord (axis r) H z (z+h) ≤ chord (axis r) H y (y+h) := by
  let k := chord (axis r) H y (y+h)
  have hv := strict_axis hr
  have h1 := sub_pos.mpr (hv xy)
  have h2 := sub_pos.mpr (hv yz)
  have inc (t : ℝ) := sub_pos.mpr (hv (show t < t+h by linarith))
  have eq : H (y+h) - H y = k * (axis r (y+h) - axis r y) :=
    (div_eq_iff (inc y).ne').mp rfl
  change chord _ _ _ _ ≤ k ∨ chord _ _ _ _ ≤ k
  by_contra! hf
  have hx := (lt_div_iff₀ (inc x)).mp hf.1
  have hz := (lt_div_iff₀ (inc z)).mp hf.2
  have low := (div_le_div_iff₀ h1 h2).mp hl
  have high := (div_le_div_iff₀ (sub_pos.mpr (hv (add_lt_add_left yz h)))
    (sub_pos.mpr (hv (add_lt_add_left xy h)))).mp hu
  rw [scale r y h, scale r x h, scale r z h, ← mul_sub, ← mul_sub,
    mul_left_comm, mul_left_comm (H (y+h) - H (x+h))] at high
  have high' := (mul_le_mul_iff_right₀ (exp_pos (r*h))).mp high
  have ax := mul_lt_mul_of_pos_right hx h2
  have az := mul_lt_mul_of_pos_right hz h1
  rw [scale r x h] at ax
  rw [scale r y h] at eq
  rw [scale r z h] at az
  suffices bad : (0:ℝ) < 0 from (lt_irrefl _ bad)
  linear_combination ax + az + low + high' + (axis r z - axis r x) * eq

theorem sliding {r : ℝ} (hr : r ≠ 0) (hh : 0 < h) (hm : Modal (axis r) H) :
    NoDip (fun t => chord (axis r) H t (t+h)) := by
  intro x y z xy yz
  have hv := strict_axis hr
  rcases hm with up|down|⟨m, up, down⟩
  · exact Or.inl (before hv hh xy.le (fun i j k a₁ a₂ _ => up i j k a₁ a₂))
  · exact Or.inr (after hv hh yz.le (fun i j k a₁ a₂ _ => down i j k a₁ a₂))
  by_cases left : y+h ≤ m
  · exact Or.inl (before hv hh xy.le (fun i j k a₁ a₂ e => up i j k a₁ a₂ (e.trans left)))
  by_cases right : m ≤ y
  · exact Or.inr (after hv hh yz.le (fun i j k a₁ a₂ e => down i j k a₁ a₂ (right.trans e)))
  let a := max x (m-h)
  let c := min z m
  have ay : a < y := max_lt xy (by linarith)
  have yc : y < c := lt_min yz (by linarith)
  have ca : c ≤ m := min_le_right _ _
  have ma : m ≤ a+h := sub_le_iff_le_add.mp (le_max_right _ _)
  have inL : chord (axis r) H x (x+h) ≤ chord (axis r) H a (a+h) := by
    by_cases e : m-h ≤ x
    · simp [a, e]
    · exact before hv hh (le_max_left _ _) (fun i j k a₁ a₂ e' =>
        up i j k a₁ a₂ (e'.trans (by rw [show a = m-h from max_eq_right (le_of_not_ge e)]; linarith)))
  have inR : chord (axis r) H z (z+h) ≤ chord (axis r) H c (c+h) := by
    by_cases e : z ≤ m
    · simp [c, e]
    · exact after hv hh (min_le_left _ _) (fun i j k a₁ a₂ e' =>
        down i j k a₁ a₂ ((min_eq_right (le_of_not_ge e)).symm.le.trans e'))
  exact (straddle hr hh ay yc (up _ _ _ ay yc ca)
    (down _ _ _ (add_lt_add_left ay h) (add_lt_add_left yc h) ma)).imp
      inL.trans inR.trans


end PowerLaw

#print axioms PowerLaw.sliding
