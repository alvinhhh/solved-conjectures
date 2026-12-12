import SplcSimplex
import SplcDecision

/-! An alternative finite route to the same reports. The cubical labelling
uses a mesh depending only on the parsed table and the requested error. -/
noncomputable section
namespace SplcMarket.Table

open KuhnGrid Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]
  [Nonempty I] [Nonempty J] [Nonempty K] (D : Table I J K)

/-- Grid resolution for the cube. The later rounding step uses its own mesh. -/
def resolution (ε : ℚ) : ℕ :=
  let n := (Fintype.card I : ℚ)
  let m := (Fintype.card J : ℚ)
  let L := 2 * (m*D.B*D.peak+1) / D.floorBudget
  let δ := D.allowance D.floorBudget D.peak ε / (4*n*max 1 (max D.B L))
  ⌈(1+D.lipschitz D.floorBudget D.peak*(1+n)) / δ⌉₊

variable {D} {ε : ℚ}

theorem Valid.resolution_eq (h : D.Valid) (ε : ℚ) :
    D.resolution ε =
      ⌈(1+h.market.modulus*(1+(Fintype.card I : ℝ))) / h.market.target ε⌉₊ := by
  unfold resolution
  rw [← ceil_cast]
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_max, Rat.cast_one, Rat.cast_ofNat, h.represents.allowance_eq rfl rfl,
    h.represents.lipschitz_eq rfl rfl]
  rfl

theorem Valid.resolution_pos (h : D.Valid) (he : 0 < ε) : 0 < D.resolution ε := by
  rw [h.resolution_eq, Nat.ceil_pos]
  have := h.market.modulus_pos
  exact div_pos (by positivity) (h.market.target_pos (Rat.cast_pos.mpr he))

variable {n : ℕ} (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n)

def Valid.cube (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) : SpernerCube :=
  Grid.grid e h.market.onCube (fun _ hw => h.market.onCube_range hw) (h.resolution_pos he)

theorem Valid.complete (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :
    ∃ v : Fin (n+1) → Fin n → Fin (D.resolution ε+1),
      complete_simplex (h.cube he e) n v ∧ ∃ a, (h.cube he e).RL (v a) = n := by
  obtain ⟨v,hv⟩ := weaker_cubical_sperner (h.cube he e)
  exact ⟨v,hv,hv.2.symm.subset (le_refl n)⟩

/-- The decoder is correct for every complete simplex and every vertex
with the final color, for any enumeration of the coordinates. -/
theorem Valid.simplex_decode [DecidableEq I]
    {v : Fin (n+1) → Fin n → Fin (D.resolution ε+1)}
    (hv : complete_simplex (h.cube he e) n v)
    {a : Fin (n+1)} (ha : (h.cube he e).RL (v a) = n) (u : I) :
    let M := h.market
    let w := Grid.point e (D.resolution ε) (v a)
    let s := quantize (M.fromCube w) (M.mesh (M.accuracy ε)) u
    ∃ x p, D.verify ε x p = true ∧
      (∀ j, (x j : ℝ) = M.allocation s (M.tolerance ε) j) ∧
      (∀ i j, (p i j : ℝ) = s.p i j) := by
  apply h.decode he (fun t => (Grid.point_mem e (v a) t).1) _ u
  intro t
  have hp := h.resolution_pos he
  apply (Grid.residual e h.market.onCube (fun _ hw => h.market.onCube_range hw)
    hp (fun _ _ hx hy _ hd hn => h.market.onCube_bound hx hy hd hn) hv ha t).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ) < D.resolution ε), mul_comm (h.market.target ε),
    ← div_le_iff₀ (h.market.target_pos (Rat.cast_pos.mpr he))]
  rw [h.resolution_eq]
  exact Nat.le_ceil _

end SplcMarket.Table
end

#print axioms SplcMarket.Table.resolution
#print axioms SplcMarket.Table.Valid.resolution_eq
#print axioms SplcMarket.Table.Valid.resolution_pos
#print axioms SplcMarket.Table.Valid.cube
#print axioms SplcMarket.Table.Valid.complete
#print axioms SplcMarket.Table.Valid.simplex_decode
