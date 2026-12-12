import SplcBreaks
import SplcTelescope

/-! Expand the independent curves into a common table, using a single
slot for shared positive breakpoints and trailing padding at the budget. -/
namespace SplcMarket.Pieces

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (P : Pieces I J T)

def common : Table I J (Fin P.width) where
  B := P.B
  budget := P.budget
  len j k := P.cut j (k.val+1) - P.cut j k.val
  slope i j k := P.base i j + ∑ t, if P.cut j (k.val+1) ≤ P.stop i j t then P.drop i j t else 0

variable {P}

theorem Valid.common_valid (h : P.Valid) : P.common.Valid where
  positive := h.budgets
  total := h.total
  nonneg j k := sub_nonneg.mpr (h.cut_mono j (Nat.le_succ k.val))
  capacity j := by
    have hh := increments (P.cut j) P.width
    rw [h.final,show P.cut j 0 = 0 from rfl,sub_zero] at hh
    exact hh
  slopes i j k := by
    apply add_nonneg (h.tail i j)
    apply Finset.sum_nonneg
    intro t _
    split
    · exact h.decrease i j t
    · exact le_rfl
  decreasing i j := by
    intro a b hab
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro t _
    have hu : P.cut j (a.val+1) ≤ P.cut j (b.val+1) :=
      h.cut_mono j (Nat.succ_le_succ hab)
    split
    · rename_i hb
      simp only [hu.trans hb, ↓reduceIte,le_refl]
    · split
      · exact h.decrease i j t
      · exact le_rfl

noncomputable def component (P : Pieces I J T) (i : I) (j : J) (x : ℝ) :=
  (P.base i j : ℝ) * x + ∑ t, (P.drop i j t : ℝ) * min x (P.stop i j t)

noncomputable def value (P : Pieces I J T) (i : I) (x : J → ℝ) :=
  ∑ j, P.component i j (x j)

omit [Fintype J] in
theorem Valid.real_cut (h : P.Valid) (j : J) : Monotone fun r => (P.cut j r : ℝ) :=
  fun _ _ ha => Rat.cast_le.mpr (h.cut_mono j ha)

theorem Valid.whole (h : P.Valid) (j : J) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ P.B) :
    (∑ k, front (fun r => (P.common.len j r : ℝ)) x k) = x := by
  let F := fun r => (P.cut j r : ℝ)
  have hz : F 0 = 0 := by simp [F,cut]
  have hf : x ≤ F P.width := by simpa only [F,h.final] using hx.2
  have eq : (fun r => (P.common.len j r : ℝ)) =
      (fun r : Fin P.width => F (r.val+1)-F r.val) := by
    funext r
    exact Rat.cast_sub _ _
  rw [eq]
  simp_rw [levels_front F (h.real_cut j) hz]
  have hs := increments (fun m => min x (F m)) P.width
  rwa [hz,min_eq_right hx.1,min_eq_left hf,sub_zero] at hs

theorem Valid.capped (h : P.Valid) (i : I) (j : J) (t : T) (x : ℝ) (hx : 0 ≤ x) :
    (∑ k : Fin P.width, if P.cut j (k.val+1) ≤ P.stop i j t then
      front (fun r => (P.common.len j r : ℝ)) x k else 0) = min x (P.stop i j t) := by
  obtain ⟨a,ha⟩ := P.stop_hit i j t
  have hb := h.endpoint i j t
  have he := levels_capped (fun r => (P.cut j r : ℝ)) (h.real_cut j)
    (by simp [cut]) (n := P.width) hx (Rat.cast_nonneg.mpr hb.1)
    (by rw [h.final]; exact Rat.cast_le.mpr hb.2)
    ⟨a,congrArg (fun r : ℚ => (r : ℝ)) ha⟩
  simpa only [common, Rat.cast_sub,Rat.cast_le] using he

theorem Valid.expand (h : P.Valid) (i : I) (j : J) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ P.B) :
    (∑ k, (P.common.slope i j k : ℝ) * front (fun r => (P.common.len j r : ℝ)) x k) =
      P.component i j x := by
  let f := fun k => front (fun r => (P.common.len j r : ℝ)) x k
  have eq (k : Fin P.width) : (P.common.slope i j k : ℝ) * f k =
      P.base i j * f k + ∑ t, (P.drop i j t : ℝ) *
        (if P.cut j (k.val+1) ≤ P.stop i j t then f k else 0) := by
    rw [common]
    simp only [Rat.cast_add, Rat.cast_sum,add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp
  rw [Finset.sum_congr rfl (fun k _ => eq k),Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k t =>
      (P.drop i j t : ℝ) * (if P.cut j (k.val+1) ≤ P.stop i j t then f k else 0))]
  simp only [f, h.whole j x hx,← Finset.mul_sum,h.capped i j _ x hx.1,component]

end SplcMarket.Pieces

#print axioms SplcMarket.Pieces.common
#print axioms SplcMarket.Pieces.Valid.common_valid
#print axioms SplcMarket.Pieces.component
#print axioms SplcMarket.Pieces.value
#print axioms SplcMarket.Pieces.Valid.real_cut
#print axioms SplcMarket.Pieces.Valid.whole
#print axioms SplcMarket.Pieces.Valid.capped
#print axioms SplcMarket.Pieces.Valid.expand
