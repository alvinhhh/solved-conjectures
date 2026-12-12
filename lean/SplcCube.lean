import SplcProjection

/-! The market as one continuous update on a cube, with explicit error bounds. -/
noncomputable section
namespace SplcMarket.Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (M : Market I J K)

def expand (x : Key I J K → ℝ) (t : Key I J K) := M.height * x t

def fromCube (x : Key I J K → ℝ) := M.project (M.expand x)

def onCube (x : Key I J K → ℝ) (t : Key I J K) :=
  pack (M.step (M.fromCube x)) t / M.height

variable [Nonempty I] {x y : Key I J K → ℝ} {δ ρ : ℝ}

theorem fromCube_mem (hx : ∀ t, 0 ≤ x t) : M.Domain (M.fromCube x) :=
  M.project_mem fun t => mul_nonneg M.height_pos.le (hx t)

theorem onCube_range (hx : ∀ t, 0 ≤ x t) (t : Key I J K) :
    0 ≤ M.onCube x t ∧ M.onCube x t ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := (M.fromCube_mem hx).step_mem.bounds t
  exact ⟨div_nonneg h₁ M.height_pos.le, (div_le_one M.height_pos).mpr h₂⟩

theorem fromCube_bound (hy : ∀ t, 0 ≤ y t) (hd : 0 ≤ δ)
    (h : ∀ t, |x t - y t| ≤ δ) :
    Near (M.fromCube x) (M.fromCube y)
      ((1 + Fintype.card I : ℝ) * (M.height * δ)) := by
  refine M.project_bound (fun t => mul_nonneg M.height_pos.le (hy t))
    (mul_nonneg M.height_pos.le hd) ?_
  intro t
  unfold expand
  rw [← mul_sub, abs_mul, abs_of_pos M.height_pos]
  exact mul_le_mul_of_nonneg_left (h t) M.height_pos.le

theorem onCube_bound (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hd : 0 ≤ δ)
    (h : ∀ t, |x t - y t| ≤ δ) (t : Key I J K) :
    |M.onCube x t - M.onCube y t| ≤ M.modulus * (1 + Fintype.card I) * δ := by
  have a := (step_bound (M.fromCube_mem hx) (M.fromCube_mem hy)
    (M.fromCube_bound hy hd h)).packed t
  unfold onCube
  rw [← sub_div, abs_div, abs_of_pos M.height_pos, div_le_iff₀ M.height_pos]
  exact a.trans_eq (by ring)

theorem fromCube_step (hx : ∀ t, 0 ≤ x t) :
    M.fromCube (M.onCube x) = M.step (M.fromCube x) := by
  have h : M.expand (M.onCube x) = pack (M.step (M.fromCube x)) := by
    funext t
    exact mul_div_cancel₀ _ M.height_pos.ne'
  unfold fromCube
  rw [h]
  exact (M.fromCube_mem hx).step_mem.fixed

/-- The tolerance used in the search reduction is enough even after projection. -/
theorem cube_transfer (hx : ∀ t, 0 ≤ x t) (hp : 0 ≤ ρ)
    (h : ∀ t, |M.onCube x t - x t| ≤ ρ / (4 * Fintype.card I * M.height)) :
    M.Residual (M.fromCube x) (ρ/2) := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hi := zero_lt_one.trans_le hn
  have hh := M.height_pos
  have hk := M.fromCube_bound hx (δ := ρ / (4 * Fintype.card I * M.height))
    (by positivity) h
  rw [M.fromCube_step hx] at hk
  have hc : (1 + Fintype.card I : ℝ) *
      (M.height * (ρ / (4 * Fintype.card I * M.height))) ≤ ρ/2 := by
    calc
      _ ≤ (2 * (Fintype.card I : ℝ)) *
          (M.height * (ρ / (4 * Fintype.card I * M.height))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ρ / 2 := by field_simp; ring
  exact ⟨M.fromCube_mem hx, by positivity, fun i j k => (hk.y i j k).trans hc,
    fun i => (hk.l i).trans hc, fun i j => (hk.p i j).trans hc⟩

end SplcMarket.Market
end

#print axioms SplcMarket.Market.expand
#print axioms SplcMarket.Market.fromCube
#print axioms SplcMarket.Market.onCube
#print axioms SplcMarket.Market.fromCube_mem
#print axioms SplcMarket.Market.onCube_range
#print axioms SplcMarket.Market.fromCube_bound
#print axioms SplcMarket.Market.onCube_bound
#print axioms SplcMarket.Market.fromCube_step
#print axioms SplcMarket.Market.cube_transfer
