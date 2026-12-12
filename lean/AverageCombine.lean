import AverageExact

/-! Combining finite-aspect and dense estimates into uniform asymptotics. -/
noncomputable section
namespace Transport.Average

def DenseEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T M : ℕ, 0 < T ∧ ∀ m n : ℕ, M ≤ m → m ≤ n →
    T*n ≤ m*(m-1) → (1-ε)*U m n ≤ (D m n:ℝ)

def BoundedEstimate : Prop :=
  ∀ T : ℕ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
    2*n ≤ m*(m-1) → m*(m-1) ≤ T*n → (1-ε)*U m n ≤ (D m n:ℝ)

def UniformEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
    (1-ε)*U m n ≤ (D m n:ℝ)

theorem combine (hd : DenseEstimate) (hb : BoundedEstimate) : UniformEstimate := by
  intro ε hε
  obtain ⟨T,K,hT,hK⟩ := hd ε hε
  obtain ⟨L,hL⟩ := hb T hT ε hε
  refine ⟨max 3 (max K L),?_⟩
  intro m n hm hmn
  by_cases hs : m*(m-1) ≤ 2*n
  · rw [D_eq_U (by omega) hs]
    have hp := U_pos (by omega : 2 ≤ m) (by omega : 0 < n)
    exact mul_le_of_le_one_left hp.le (by linarith)
  rcases le_total (T*n) (m*(m-1)) with h | h
  · exact hK m n (by omega) hmn h
  · exact hL m n (by omega) hmn (by omega) h

theorem ratio_of_uniform (hu : UniformEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → |(D m n:ℝ)/U m n - 1| < ε := by
  obtain ⟨M,hM⟩ := hu (ε/2) (by linarith)
  refine ⟨max 2 M,?_⟩
  intro m n hm hmn
  have hp := U_pos (by omega : 2 ≤ m) (by omega : 0 < n)
  have a := (le_div_iff₀ hp).mpr (hM m n (by omega) hmn)
  have b : (D m n:ℝ)/U m n ≤ 1 :=
    (div_le_iff₀ hp).mpr (by rw [one_mul]; exact D_le_U (by omega) hmn)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The two average excesses have the same relative error as total excess. -/
theorem mean_ratios_of_uniform (hu : UniformEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      ∃ x y : ℝ, IsGreatest (means m n) (x,y) ∧
        |(x - (n:ℝ)/m)/(U m n/m) - 1| < ε ∧ |(y-1)/(U m n/n) - 1| < ε := by
  obtain ⟨M,hM⟩ := ratio_of_uniform hu ε hε
  refine ⟨max 2 M,?_⟩
  intro m n hm hmn
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr := hM m n (by omega) hmn
  refine ⟨_,_,exact_means (by omega : 1 ≤ m) hmn,?_,?_⟩
  · rw [add_sub_cancel_left,div_div_div_cancel_right₀ hp.ne']
    exact hr
  · rw [add_sub_cancel_left,div_div_div_cancel_right₀ hq.ne']
    exact hr

end Transport.Average
