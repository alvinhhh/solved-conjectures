import WalkSystem
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! A mean defined by the tail sum, independently of the first-step equations. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y : α} {h : α → ℝ}

/-- The probability of avoiding y at times 0,...,j, starting at x.
One step chooses a neighbor uniformly. -/
def survive (G : Graph α) (y : α) : ℕ → α → ℝ
  | 0, x => if x = y then 0 else 1
  | j+1, x => if x = y then 0 else (∑ w ∈ G.N x, survive G y j w) / G.D x

/-- The mean time stopped at the deterministic horizon n. -/
def trunc (G : Graph α) (y : α) (n : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range n, G.survive y j x

/-- Mean first visit time as the supremum of finite tail sums.
Only used for reachable targets, where the sums are bounded. -/
def mean (G : Graph α) (x y : α) : ℝ := ⨆ j : ℕ, G.trunc y j x

omit [DecidableEq α] in
lemma Reaches.pos (hr : G.Reaches y) (hx : x ∈ G.V) (hxy : x ≠ y) :
    0 < (G.D x:ℝ) := by
  obtain ⟨z,hz,w,hw,_⟩ := hr {x} (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by simpa using hxy.symm)
  rw [mem_singleton] at hz
  subst z
  exact_mod_cast (card_pos.mpr ⟨w,hw⟩ : 0 < (G.N x).card)

lemma survival_bounds (G : Graph α) (y : α) (n : ℕ) (x : α) :
    0 ≤ G.survive y n x ∧ G.survive y n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [survive]; split <;> simp
  | succ n ih =>
    rw [survive]
    split
    · simp
    · have hn : 0 ≤ ∑ w ∈ G.N x, G.survive y n w := sum_nonneg (fun w _ => (ih w).1)
      have hu : (∑ w ∈ G.N x, G.survive y n w) ≤ (G.D x:ℝ) := by
        calc
          _ ≤ ∑ _w ∈ G.N x, (1:ℝ) := sum_le_sum (fun w _ => (ih w).2)
          _ = _ := by simp [D]
      refine ⟨div_nonneg hn (Nat.cast_nonneg _), ?_⟩
      by_cases hd : (G.D x:ℝ) = 0
      · simp [hd]
      exact (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd))).mpr
        (by simpa using hu)

@[simp] lemma trunc_zero (G : Graph α) (x y : α) : G.trunc y 0 x = 0 := by
  simp [trunc]

@[simp] lemma trunc_target (G : Graph α) (y : α) (n : ℕ) : G.trunc y n y = 0 := by
  apply sum_eq_zero
  intro j _
  cases j <;> simp [survive]

lemma trunc_mono (G : Graph α) (x y : α) {i j : ℕ} (hij : i ≤ j) :
    G.trunc y i x ≤ G.trunc y j x := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih =>
    unfold trunc at ih ⊢
    rw [sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (G.survival_bounds y j x).1)

lemma trunc_step (hr : G.Reaches y) (hx : x ∈ G.V) (hxy : x ≠ y) (n : ℕ) :
    (G.D x:ℝ) * (G.trunc y (n+1) x - 1) = ∑ w ∈ G.N x, G.trunc y n w := by
  have hd := hr.pos hx hxy
  unfold trunc
  rw [sum_range_succ']
  simp only [survive,ite_eq_right hxy,div_eq_mul_inv,←sum_mul,add_sub_cancel_right]
  rw [sum_comm]
  rw [mul_comm _ (G.D x:ℝ)⁻¹, mul_inv_cancel_left₀ hd.ne']

lemma trunc_bound (hy : y ∈ G.V) (hr : G.Reaches y) (e : G.Solution y h) (n : ℕ) :
    ∀ x ∈ G.V, G.trunc y n x ≤ h x := by
  induction n with
  | zero =>
    have hn : ∀ x ∈ G.V, (0:ℝ) ≤ h x := by
      apply comparison (f := fun _ => 0) hy hr e.1.ge
      intro x hx hxy
      rw [e.2 x hx hxy]
      apply sum_nonpos
      intro v _
      simp
    simpa using hn
  | succ n ih =>
    intro x hx
    by_cases hxy : x = y
    · rw [hxy,trunc_target,e.1]
    have he := e.2 x hx hxy
    rw [G.drift_expand] at he
    have hs := sum_le_sum (s := G.N x) (fun w hw => ih w (G.sub x hw))
    rw [← trunc_step hr hx hxy] at hs
    apply le_of_mul_le_mul_left _ (hr.pos hx hxy)
    linarith

lemma trunc_le_mean (hy : y ∈ G.V) (hr : G.Reaches y) (e : G.Solution y h)
    (hx : x ∈ G.V) (n : ℕ) : G.trunc y n x ≤ G.mean x y := by
  have hb : BddAbove (Set.range fun j => G.trunc y j x) := by
    refine ⟨h x,?_⟩
    rintro _ ⟨j,rfl⟩
    exact trunc_bound hy hr e j x hx
  exact le_ciSup hb n

lemma finite_horizon (G : Graph α) (y : α) (S : Finset α) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ u ∈ S, G.mean u y - ε ≤ G.trunc y n u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert u S _ ih =>
    obtain ⟨i, hi⟩ := ih
    have hlt : G.mean u y - ε < ⨆ j, G.trunc y j u := sub_lt_self _ hε
    obtain ⟨j,hj⟩ := exists_lt_of_lt_ciSup hlt
    refine ⟨max i j, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hj.le.trans (G.trunc_mono _ _ (le_max_right _ _))
    · exact (hi w hw).trans (G.trunc_mono _ _ (le_max_left _ _))

lemma mean_eq_solution (hy : y ∈ G.V) (hr : G.Reaches y) (e : G.Solution y h) :
    ∀ x ∈ G.V, G.mean x y = h x := by
  have hu (x : α) (hx : x ∈ G.V) : G.mean x y ≤ h x :=
    ciSup_le fun n => trunc_bound hy hr e n x hx
  have hl : ∀ x ∈ G.V, h x ≤ G.mean x y := by
    have h0 := trunc_le_mean hy hr e hy 0
    rw [trunc_zero, ← e.1] at h0
    apply comparison (g := fun x => G.mean x y) hy hr h0
    intro x hx hxy
    rw [e.2 x hx hxy, G.drift_expand]
    by_contra hneg
    have hd := hr.pos hx hxy
    let δ := (∑ z ∈ G.N x, G.mean z y) - (G.D x:ℝ) * (G.mean x y - 1)
    have hδ : 0 < δ := by unfold δ; linarith
    let ε := δ / (2*(G.D x:ℝ))
    have hε : 0 < ε := div_pos hδ (by linarith)
    obtain ⟨n,hn⟩ := G.finite_horizon y (G.N x) ε hε
    have hs := sum_le_sum hn
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← trunc_step hr hx hxy] at hs
    have hi := mul_le_mul_of_nonneg_left (trunc_le_mean hy hr e hx (n+1)) hd.le
    have he : ε * (2*(G.D x:ℝ)) = δ := div_mul_cancel₀ _ (by linarith)
    unfold δ at he hδ
    unfold D at hi hs hδ he
    linarith
  exact fun x hx => le_antisymm (hu x hx) (hl x hx)

theorem mean_hits (hc : G.Connected) : G.Hits G.mean := by
  intro y hy
  obtain ⟨h,he⟩ := solution_exists hy (hc y hy)
  have ha := mean_eq_solution hy (hc y hy) he
  refine ⟨(ha y hy).trans he.1,?_⟩
  intro x hx hxy
  rw [← he.2 x hx hxy]
  apply sum_congr rfl
  intro z hz
  simp only [ha x hx,ha z (G.sub x hz)]

end WalkExtrema.Graph
