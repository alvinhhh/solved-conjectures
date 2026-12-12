import SplcColumn

/-! Packing, projection and residual transfer in the sup norm. -/
noncomputable section
namespace SplcMarket.Market

abbrev Key (I J K : Type) := (I × J × K) ⊕ I ⊕ (I × J)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def pack (s : State I J K) : Key I J K → ℝ
  | .inl (i,j,k) => s.y i j k
  | .inr (.inl i) => s.l i
  | .inr (.inr (i,j)) => s.p i j

variable (M : Market I J K)

def height := max 1 (max M.B M.L)

theorem height_pos : 0 < M.height := zero_lt_one.trans_le (le_max_left _ _)

def project (v : Key I J K → ℝ) : State I J K where
  y i j k := min (v (.inl (i,j,k))) (M.len j k)
  l i := min (v (.inr (.inl i))) M.L
  p i j := balance (fun a => v (.inr (.inr (a,j)))) i

variable {M} {s r : State I J K} {δ : ℝ}

theorem Domain.bounds (h : M.Domain s) (t : Key I J K) :
    0 ≤ pack s t ∧ pack s t ≤ M.height := by
  rcases t with ⟨i,j,k⟩ | i | ⟨i,j⟩
  · exact ⟨(h.y i j k).1, (h.y i j k).2.trans ((M.len_bound j k).trans
      ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · exact ⟨(h.l i).1, (h.l i).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact ⟨h.p i j, (h.price_le i j).trans (le_max_left _ _)⟩

theorem Domain.fixed (h : M.Domain s) : M.project (pack s) = s := by
  have hy : (fun i j k => min (s.y i j k) (M.len j k)) = s.y :=
    funext fun i => funext fun j => funext fun k => min_eq_left (h.y i j k).2
  have hl : (fun i => min (s.l i) M.L) = s.l := funext fun i => min_eq_left (h.l i).2
  have hp : (fun i j => balance (fun a => s.p a j) i) = s.p :=
    funext fun i => funext fun j => balance_fixed (v := fun a => s.p a j) (h.col j) i
  unfold project
  dsimp only [pack]
  rw [hy, hl, hp]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem Near.packed (h : Near s r δ) (t : Key I J K) :
    |pack s t - pack r t| ≤ δ := by
  rcases t with ⟨i,j,k⟩ | i | ⟨i,j⟩
  · exact h.y i j k
  · exact h.l i
  · exact h.p i j

private theorem clip_min {x y : ℝ} (a : ℝ) (h : |x-y| ≤ δ) :
    |min x a - min y a| ≤ δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_le]
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy <;>
    simp only [min_eq_left hx, min_eq_left hy, min_eq_right hx, min_eq_right hy] <;>
      constructor <;> linarith

variable [Nonempty I] {v w : Key I J K → ℝ}

theorem project_mem (M : Market I J K) (hv : ∀ t, 0 ≤ v t) : M.Domain (M.project v) := by
  refine ⟨fun _ j k => ⟨le_min (hv _) (M.length_nonneg j k), min_le_right _ _⟩,
    fun _ => ⟨le_min (hv _) M.L_pos.le, min_le_right _ _⟩, ?_, ?_⟩
  · exact fun i j => balance_nonneg (v := fun a => v (.inr (.inr (a,j)))) (fun _ => hv _) i
  · exact fun j => balance_sum (fun a => v (.inr (.inr (a,j))))

theorem project_bound (M : Market I J K) (hw : ∀ t, 0 ≤ w t) (hd : 0 ≤ δ)
    (h : ∀ t, |v t - w t| ≤ δ) :
    Near (M.project v) (M.project w) ((1 + Fintype.card I : ℝ) * δ) := by
  have h₀ : δ ≤ (1 + Fintype.card I : ℝ) * δ :=
    le_mul_of_one_le_left hd (le_add_of_nonneg_right (by positivity))
  refine ⟨hd.trans h₀, ?_, ?_, ?_⟩
  · exact fun i j k => (clip_min _ (h (.inl (i,j,k)))).trans h₀
  · exact fun i => (clip_min _ (h (.inr (.inl i)))).trans h₀
  · exact fun i j => balance_lip (v := fun a => v (.inr (.inr (a,j))))
      (w := fun a => w (.inr (.inr (a,j)))) (fun _ => hw _) (fun _ => h _) i

end SplcMarket.Market
end

#print axioms SplcMarket.Market.Key
#print axioms SplcMarket.Market.pack
#print axioms SplcMarket.Market.height
#print axioms SplcMarket.Market.height_pos
#print axioms SplcMarket.Market.project
#print axioms SplcMarket.Market.Domain.bounds
#print axioms SplcMarket.Market.Domain.fixed
#print axioms SplcMarket.Market.Near.packed
#print axioms SplcMarket.Market.project_mem
#print axioms SplcMarket.Market.project_bound
