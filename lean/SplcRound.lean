import SplcGrid

/-! Residual stability at the declared integer mesh. -/
noncomputable section
namespace SplcMarket.Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {s : State I J K} {ρ δ : ℝ}

theorem Residual.weaken (h : M.Residual s δ) (hδ : δ ≤ ρ) :
    M.Residual s ρ :=
  ⟨h.mem,h.nonneg.trans hδ,fun i j k => (h.y i j k).trans hδ,
    fun i => (h.l i).trans hδ,fun i j => (h.p i j).trans hδ⟩

def mesh (M : Market I J K) (ρ : ℝ) : ℕ :=
  ⌈2 * (Fintype.card I : ℝ) * (1 + M.modulus) / ρ⌉₊

variable [Nonempty I]

theorem mesh_pos (M : Market I J K) (hp : 0 < ρ) : 0 < M.mesh ρ := by
  have h := M.modulus_pos
  apply Nat.ceil_pos.mpr
  positivity

theorem mesh_spec (M : Market I J K) (hp : 0 < ρ) :
    ρ / 2 + (1 + M.modulus) * ((Fintype.card I : ℝ) / M.mesh ρ) ≤ ρ := by
  have hq : (0 : ℝ) < M.mesh ρ := by exact_mod_cast M.mesh_pos hp
  have hl : 2 * (Fintype.card I : ℝ) * (1 + M.modulus) ≤ (M.mesh ρ : ℝ) * ρ :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hq]
  linarith only [hl]

variable [DecidableEq I]

def quantize (s : State I J K) (Q : ℕ) (u : I) : State I J K where
  y i j k := down Q (s.y i j k)
  l i := down Q (s.l i)
  p i j := column Q u (fun a => s.p a j) i

omit [Nonempty I] in
theorem Domain.quantize_bounds (h : M.Domain s) {Q : ℕ} (hQ : 0 < Q) (u : I) :
    M.Domain (quantize s Q u) ∧ Near s (quantize s Q u) ((Fintype.card I : ℝ) / Q) ∧
    (∀ i j, OnGrid Q (amount ((quantize s Q u).y i) j)) ∧
    (∀ i j, OnGrid Q ((quantize s Q u).p i j)) := by
  have cast (i : I) (j : J) :=
    column_bounds hQ u (v := fun a => s.p a j) (fun a => h.p a j) (h.col j) i
  have hb {x L : ℝ} (hx : 0 ≤ x ∧ x ≤ L) :
      0 ≤ down Q x ∧ down Q x ≤ L := by
    obtain ⟨a,b,_⟩ := down_bounds hQ hx.1
    exact ⟨a,b.trans hx.2⟩
  have hg {x : ℝ} (hx : 0 ≤ x) : |x - down Q x| ≤ (Fintype.card I : ℝ) / Q := by
    let : Nonempty I := ⟨u⟩
    obtain ⟨_,a,b⟩ := down_bounds hQ hx
    rw [abs_of_nonneg (sub_nonneg.mpr a)]
    exact b.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Fintype.card_pos (α := I)) (by positivity))
  exact ⟨⟨fun i j k => hb (h.y i j k),fun i => hb (h.l i),fun i j => (cast i j).1,
      fun j => column_sum Q u (fun i => s.p i j)⟩,
    ⟨by positivity,fun i j k => hg (h.y i j k).1,fun i => hg (h.l i).1,
      fun i j => (cast i j).2.2⟩,
    fun i j => OnGrid.sum fun k => down_grid hQ (s.y i j k),fun i j => (cast i j).2.1⟩

theorem Residual.round (h : M.Residual s (ρ / 2)) (hp : 0 < ρ) (u : I) :
    M.Residual (quantize s (M.mesh ρ) u) ρ := by
  obtain ⟨hd,hn,_⟩ := h.mem.quantize_bounds (M.mesh_pos hp) u
  exact (h.move hd hn).weaken (M.mesh_spec hp)

end SplcMarket.Market
end

#print axioms SplcMarket.Market.Residual.weaken
#print axioms SplcMarket.Market.mesh
#print axioms SplcMarket.Market.mesh_pos
#print axioms SplcMarket.Market.mesh_spec
#print axioms SplcMarket.Market.quantize
#print axioms SplcMarket.Market.Domain.quantize_bounds
#print axioms SplcMarket.Market.Residual.round
