import SplcRound

/-! The exact output convention uses reduced, nonnegative rationals. -/
noncomputable section
namespace SplcMarket

structure Short (H : ℝ) (D : ℕ) (r : ℚ) : Prop where
  nonneg : 0 ≤ r
  divides : r.den ∣ D
  denominator : r.den ≤ D
  numerator : r.num.natAbs ≤ ⌈H * D⌉₊

theorem OnGrid.short {D : ℕ} {x H : ℝ} (h : OnGrid D x) (hD : 0 < D)
    (h₀ : 0 ≤ x) (h₁ : x ≤ H) : ∃ r : ℚ, (r : ℝ) = x ∧ Short H D r := by
  obtain ⟨a, ha⟩ := h
  let r : ℚ := a / (D : ℚ)
  have he : (r : ℝ) = x := by
    simp only [r, Rat.cast_div, Rat.cast_natCast]
    exact (div_eq_iff (by positivity : (D : ℝ) ≠ 0)).mpr ha.symm
  have hd : r.den ∣ D := by
    rw [← Int.natCast_dvd_natCast]
    simp only [r, Rat.natCast_div_eq_divInt]
    exact Rat.den_dvd _ _
  have hl := Nat.le_of_dvd hD hd
  have hn : 0 ≤ r := (Rat.cast_nonneg (K := ℝ)).mp (he.symm ▸ h₀)
  have hr : (r.num.natAbs : ℝ) = x * r.den := by
    have heq := congrArg (fun q : ℚ => (q : ℝ)) r.num_div_den
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, he] at heq
    have hh : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hc : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hn)]
    exact hc.trans ((div_eq_iff hh).mp heq)
  refine ⟨r,he,hn,hd,hl,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [hr]
  exact (mul_le_mul h₁ (Nat.cast_le.mpr hl) (Nat.cast_nonneg _) (h₀.trans h₁)).trans
    (Nat.le_ceil _)

theorem rat_grid (r : ℚ) (hr : 0 ≤ r) : OnGrid r.den (r : ℝ) := by
  refine ⟨r.num.natAbs,?_⟩
  have heq := congrArg (fun q : ℚ => (q : ℝ)) r.num_div_den
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at heq
  have h : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rw [← (div_eq_iff h).mp heq]
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)]

namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {M : Market I J K} {s : State I J K} {ε : ℝ}

def accuracy (M : Market I J K) (ε : ℝ) := M.tolerance ε / M.factor

structure ShortPair (M : Market I J K) (ε : ℝ) (D : ℕ)
    (x : J → ℚ) (p : I → J → ℚ) : Prop where
  solution : M.Solution ε (fun j => x j) (fun i j => p i j)
  allocation_size : ∀ j, Short (max 1 M.B) D (x j)
  price_size : ∀ i j, Short (max 1 M.B) D (p i j)

variable [Nonempty I]

theorem accuracy_pos (M : Market I J K) (he : 0 < ε) : 0 < M.accuracy ε :=
  (M.approximation ε he).1

/-- Quantize the state and read out the answer. Every admissible
denominator for the scaling factor works, including its reduced one. -/
theorem Residual.short_pair [DecidableEq I] (h : M.Residual s (M.accuracy ε / 2))
    (he : 0 < ε) {e : ℕ} (hpos : 0 < e) (hg : OnGrid e (M.scale (M.tolerance ε)))
    (u : I) :
    let t := quantize s (M.mesh (M.accuracy ε)) u
    ∃ x p, M.ShortPair ε (e * M.mesh (M.accuracy ε)) x p ∧
      (∀ j, (x j : ℝ) = M.allocation t (M.tolerance ε) j) ∧
      (∀ i j, (p i j : ℝ) = t.p i j) := by
  let Q := M.mesh (M.accuracy ε)
  have hp := M.accuracy_pos he
  have hq : 0 < Q := M.mesh_pos hp
  have hd := Nat.mul_pos hpos hq
  let t := quantize s Q u
  let y := M.allocation t (M.tolerance ε)
  have sol : M.Solution ε y t.p := (M.approximation ε he).2.2 t (h.round hp u)
  obtain ⟨ht,_,hy,htp⟩ := h.mem.quantize_bounds hq u
  have hx (j : J) : ∃ r : ℚ, (r : ℝ) = y j ∧ Short (max 1 M.B) (e*Q) r :=
    (hg.mul (hy (largest t j) j)).short hd (sol.feasible j).1
      ((sol.feasible j).2.trans (le_max_right _ _))
  have hprice (i : I) (j : J) :
      ∃ r : ℚ, (r : ℝ) = t.p i j ∧ Short (max 1 M.B) (e*Q) r :=
    ((htp i j).refine e).short hd (sol.nonneg i j)
      ((ht.price_le i j).trans (le_max_left _ _))
  choose x hxe hxs using hx
  choose p hpe hps using hprice
  refine ⟨x,p,⟨?_,hxs,hps⟩,hxe,hpe⟩
  simpa only [hxe,hpe] using sol

end Market
end SplcMarket
end

#print axioms SplcMarket.Short
#print axioms SplcMarket.OnGrid.short
#print axioms SplcMarket.rat_grid
#print axioms SplcMarket.Market.accuracy
#print axioms SplcMarket.Market.ShortPair
#print axioms SplcMarket.Market.accuracy_pos
#print axioms SplcMarket.Market.Residual.short_pair
