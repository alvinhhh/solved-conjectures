import ArrivalModel
import Mathlib.Analysis.SpecificLimits.Basic

/-! A single deterministic rule for all finite arrival histories. -/
namespace Arrivals
open Finset Filter
open scoped Topology

/-- One strategy, independent of the horizon. Identical histories through
time t receive identical weights on all pairs visible by time t. -/
def Unrestricted (c : ℝ) : Prop :=
  ∃ A : ∀ n, Net (Fin n) → Weights (Fin n),
    (∀ n g, (∀ i j, g i j ↔ g j i) →
      Beats g c (A n g) ∧ (∀ i j, A n g i j = A n g j i)) ∧
    ∀ n m (g : Net (Fin n)) (f : Net (Fin m)),
      (∀ i j, g i j ↔ g j i) → (∀ i j, f i j ↔ f j i) →
      ∀ t (hn : t < n) (hm : t < m),
        (∀ i j (hi : i ≤ t) (hj : j ≤ t),
          g ⟨i, hi.trans_lt hn⟩ ⟨j, hj.trans_lt hn⟩ ↔
          f ⟨i, hi.trans_lt hm⟩ ⟨j, hj.trans_lt hm⟩) →
        ∀ i j (hi : i ≤ t) (hj : j ≤ t),
          A n g ⟨i, hi.trans_lt hn⟩ ⟨j, hj.trans_lt hn⟩ =
          A m f ⟨i, hi.trans_lt hm⟩ ⟨j, hj.trans_lt hm⟩

variable {n m : ℕ}

/-- Append isolated vertices, or zero weights on pairs involving them. -/
private def extend {α : Type} (d : α) (m : ℕ) (x : Fin n → Fin n → α)
    (i j : Fin m) : α :=
  if h : i.val < n ∧ j.val < n then x ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else d

private theorem extend_at {α : Type} (d : α) (x : Fin n → Fin n → α)
    {i j : Fin m} (hi : i.val < n) (hj : j.val < n) :
    extend d m x i j = x ⟨i.val, hi⟩ ⟨j.val, hj⟩ :=
  dite_eq_left ⟨hi, hj⟩

private theorem extend_cast {α : Type} (d : α) (x : Fin n → Fin n → α)
    (h : n ≤ m) (i j : Fin n) :
    extend d m x (Fin.castLE h i) (Fin.castLE h j) = x i j :=
  extend_at d x i.isLt j.isLt

private theorem extend_symm {g : Net (Fin n)} (hg : ∀ i j, g i j ↔ g j i)
    (i j : Fin m) : extend False m g i j ↔ extend False m g j i := by
  by_cases h : i.val < n ∧ j.val < n
  · rw [extend_at False g h.1 h.2, extend_at False g h.2 h.1]
    exact hg _ _
  · rw [extend, dite_eq_right h, extend, dite_eq_right (mt And.symm h)]

private theorem extend_binary {z : Weights (Fin n)} (hz : Binary z) :
    Binary (extend 0 m z) := by
  intro i j
  unfold extend
  split
  · exact hz _ _
  · exact Or.inl rfl

private theorem sum_prefix (h : n ≤ m) (x : Fin m → ℝ)
    (hx : ∀ i, ¬i.val < n → x i = 0) :
    ∑ i, x i = ∑ i : Fin n, x (Fin.castLE h i) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) ?_ _ _ ?_ (fun _ => rfl)
  · exact fun i j e => Fin.ext (congrArg (@Fin.val m) e)
  · exact fun i hi => hx i fun hi' => hi ⟨⟨i.val, hi'⟩, rfl⟩

private theorem extend_row (h : n ≤ m) (x : Weights (Fin n)) (i : Fin n) :
    ∑ j, extend 0 m x (Fin.castLE h i) j = ∑ j, x i j := by
  rw [sum_prefix h _ (fun _ hj => dite_eq_right (fun h => hj h.2))]
  exact sum_congr rfl (fun j _ => extend_cast 0 x h i j)

private theorem extend_col (h : n ≤ m) (x : Weights (Fin n)) (j : Fin n) :
    ∑ i, extend 0 m x i (Fin.castLE h j) = ∑ i, x i j := by
  rw [sum_prefix h _ (fun _ hi => dite_eq_right (fun h => hi h.1))]
  exact sum_congr rfl (fun i _ => extend_cast 0 x h i j)

private theorem extend_mass (h : n ≤ m) (x : Weights (Fin n)) :
    mass (extend 0 m x) = mass x := by
  unfold mass
  rw [sum_prefix h _ (fun _ hi => sum_eq_zero fun _ _ => dite_eq_right (fun h => hi h.1))]
  exact sum_congr rfl (fun i _ => extend_row h x i)

private theorem extend_legal (h : n ≤ m) (g : Net (Fin n)) (x : Weights (Fin n)) :
    Legal (extend False m g) (extend 0 m x) ↔ Legal g x := by
  constructor
  · intro hx
    constructor
    · intro i j
      rw [← extend_cast 0 x h i j]
      exact hx.pos _ _
    · intro i j hno
      rw [← extend_cast 0 x h i j]
      exact hx.supp _ _ (by rwa [extend_cast])
    · intro i
      rw [← extend_row h]
      exact hx.row _
    · intro j
      rw [← extend_col h]
      exact hx.col _
  · intro hx
    constructor
    · intro i j
      unfold extend
      split
      · exact hx.pos _ _
      · exact le_rfl
    · intro i j hno
      by_cases hij : i.val < n ∧ j.val < n
      · rw [extend_at 0 x hij.1 hij.2]
        rw [extend_at False g hij.1 hij.2] at hno
        exact hx.supp _ _ hno
      · exact dite_eq_right hij
    · intro i
      by_cases hi : i.val < n
      · exact (extend_row h x ⟨i.val, hi⟩).le.trans (hx.row _)
      · simp [extend, hi]
    · intro j
      by_cases hj : j.val < n
      · exact (extend_col h x ⟨j.val, hj⟩).le.trans (hx.col _)
      · simp [extend, hj]

/-- No weight can be lost by removing the appended isolated vertices. -/
private theorem recover (h : n ≤ m) {g : Net (Fin n)} {y : Weights (Fin m)}
    (hy : Legal (extend False m g) y) :
    extend 0 m (fun i j => y (Fin.castLE h i) (Fin.castLE h j)) = y := by
  funext i j
  unfold extend
  split
  · rfl
  · next h => exact (hy.supp _ _ (by simp [extend, h])).symm

private def Guarantee (g : Net (Fin n)) (c loss : ℝ) (x : Weights (Fin n)) : Prop :=
  Legal g x ∧ (∀ i j, x i j = x j i) ∧
  ∀ z, Legal g z → Binary z → c * mass z ≤ mass x + loss

/-- Restrict a solution to the original vertices. The comparator is
extended by zero, so neither side of the objective inequality changes. -/
private theorem restrict_guarantee (h : n ≤ m) {g : Net (Fin n)} {c loss : ℝ}
    {y : Weights (Fin m)} (hy : Guarantee (extend False m g) c loss y) :
    Guarantee g c loss (fun i j => y (Fin.castLE h i) (Fin.castLE h j)) := by
  let x : Weights (Fin n) := fun i j => y (Fin.castLE h i) (Fin.castLE h j)
  have he : extend 0 m x = y := recover h hy.1
  refine ⟨(extend_legal h g x).mp (he.symm ▸ hy.1), fun i j => hy.2.1 _ _, ?_⟩
  intro z hz hb
  have bound := hy.2.2 _ ((extend_legal h g z).mpr hz) (extend_binary hb)
  have eq : mass y = mass x := he ▸ extend_mass h x
  rw [extend_mass h, eq] at bound
  exact bound

/-- The rule at stage k has k + 1 vertices. Values for shorter stages
are irrelevant, since every input size is eventually covered. -/
private noncomputable def sample (k : ℕ)
    (B : Net (Fin (k + 1)) → Weights (Fin (k + 1))) (g : Net (Fin n)) :
    Weights (Fin n) :=
  if h : n ≤ k + 1 then
    fun i j => B (extend False (k + 1) g) (Fin.castLE h i) (Fin.castLE h j)
  else fun _ _ => 0

private theorem sample_same {k : ℕ} {g : Net (Fin n)} {f : Net (Fin m)}
    {t : ℕ} (hn : t < n) (hm : t < m)
    (agree : ∀ i j (hi : i ≤ t) (hj : j ≤ t),
      g ⟨i, hi.trans_lt hn⟩ ⟨j, hj.trans_lt hn⟩ ↔
      f ⟨i, hi.trans_lt hm⟩ ⟨j, hj.trans_lt hm⟩) :
    Same (extend False k g) (extend False k f) t := by
  intro i j hi hj
  rw [extend_at False g (hi.trans_lt hn) (hj.trans_lt hn),
      extend_at False f (hi.trans_lt hm) (hj.trans_lt hm)]
  exact agree _ _ hi hj

/-- Every coordinate lies eventually in a compact interval. -/
private theorem converge (u : Ultrafilter ℕ) {g : Net (Fin n)}
    (x : ℕ → Weights (Fin n)) (hx : ∀ᶠ k in (u : Filter ℕ), Legal g (x k))
    (i j : Fin n) :
    Tendsto (fun k => x k i j) u (𝓝 (limUnder u (fun k => x k i j))) := by
  let a := fun k => x k i j
  have bounded : Set.Icc (0 : ℝ) 1 ∈ u.map a := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ k in (u : Filter ℕ), x k i j ∈ Set.Icc (0 : ℝ) 1
    exact hx.mono fun k hk =>
      ⟨hk.pos i j, (single_le_sum (fun b _ => hk.pos i b) (mem_univ j)).trans (hk.row i)⟩
  obtain ⟨b, _, hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bounded
  exact tendsto_nhds_limUnder ⟨b, hb⟩

/-- Pass the constraints and each fixed comparator inequality to the limit. -/
private theorem exact_guarantee {l : Filter ℕ} [l.NeBot]
    {g : Net (Fin n)} {c : ℝ} {loss : ℕ → ℝ} {x : ℕ → Weights (Fin n)}
    {y : Weights (Fin n)} (hloss : Tendsto loss l (𝓝 0))
    (hx : ∀ᶠ k in l, Guarantee g c (loss k) (x k))
    (hy : ∀ i j, Tendsto (fun k => x k i j) l (𝓝 (y i j))) :
    Beats g c y ∧ (∀ i j, y i j = y j i) := by
  have rows (i : Fin n) :
      Tendsto (fun k => ∑ j, x k i j) l (𝓝 (∑ j, y i j)) :=
    tendsto_finsetSum univ (fun j _ => hy i j)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun i j => ge_of_tendsto (hy i j) (hx.mono fun _ h => h.1.pos i j)
  · intro i j hno
    exact tendsto_nhds_unique_of_eventuallyEq (hy i j) tendsto_const_nhds
      (hx.mono fun _ h => h.1.supp _ _ hno)
  · exact fun i => le_of_tendsto (rows i) (hx.mono fun _ h => h.1.row i)
  · intro j
    have col : Tendsto (fun k => ∑ i, x k i j) l (𝓝 (∑ i, y i j)) :=
      tendsto_finsetSum univ (fun i _ => hy i j)
    exact le_of_tendsto col (hx.mono fun _ h => h.1.col j)
  · intro z hz hb
    have total : Tendsto (fun k => mass (x k)) l (𝓝 (mass y)) :=
      tendsto_finsetSum univ (fun i _ => rows i)
    have bound := ge_of_tendsto (total.add hloss) (hx.mono fun _ h => h.2.2 z hz hb)
    rwa [add_zero] at bound
  · intro i j
    exact tendsto_nhds_unique_of_eventuallyEq (hy i j) (hy j i)
      (hx.mono fun _ h => h.2.1 i j)

/-- A deterministic rule for each finite horizon with arbitrarily small
additive loss yields a single horizon-independent rule with zero loss. -/
theorem global_of_finite {c : ℝ}
    (h : ∀ (n : ℕ), 0 < n → ∀ ε : ℝ, 0 < ε → FiniteRule n c ε) :
    Unrestricted c := by
  let loss := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have stage (k : ℕ) : FiniteRule (k + 1) c (loss k) :=
    h _ (Nat.succ_pos k) _ (by unfold loss; positivity)
  let B := fun k => Classical.choose (stage k)
  have spec (k : ℕ) := Classical.choose_spec (stage k)
  let x := fun (n : ℕ) (g : Net (Fin n)) (k : ℕ) => sample k (B k) g
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have large (n : ℕ) : ∀ᶠ k in (u : Filter ℕ), n ≤ k + 1 :=
    ((eventually_ge_atTop n).filter_mono hu).mono fun k hk => hk.trans (Nat.le_succ k)
  have good (n : ℕ) (g : Net (Fin n)) (hg : ∀ i j, g i j ↔ g j i) :
      ∀ᶠ k in (u : Filter ℕ), Guarantee g c (loss k) (x n g k) := by
    refine (large n).mono fun k hk => ?_
    unfold x sample
    rw [dite_eq_left hk]
    exact restrict_guarantee hk ((spec k).1 _ (extend_symm hg))
  let A := fun (n : ℕ) (g : Net (Fin n)) (i j : Fin n) =>
    limUnder u (fun k => x n g k i j)
  have conv (n : ℕ) (g : Net (Fin n)) (hg : ∀ i j, g i j ↔ g j i) (i j : Fin n) :
      Tendsto (fun k => x n g k i j) u (𝓝 (A n g i j)) :=
    converge u (x n g) ((good n g hg).mono fun _ hk => hk.1) i j
  refine ⟨A, ?_, ?_⟩
  · intro n g hg
    have decay : Tendsto loss u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
    exact exact_guarantee decay (good n g hg) (conv n g hg)
  · intro n m g f hg hf t hn hm agree i j hi hj
    refine tendsto_nhds_unique_of_eventuallyEq (conv n g hg _ _) (conv m f hf _ _) ?_
    refine ((large n).and (large m)).mono fun k hk => ?_
    change x n g k ⟨i, hi.trans_lt hn⟩ ⟨j, hj.trans_lt hn⟩ =
      x m f k ⟨i, hi.trans_lt hm⟩ ⟨j, hj.trans_lt hm⟩
    unfold x sample
    rw [dite_eq_left hk.1, dite_eq_left hk.2]
    exact (spec k).2 _ _ (extend_symm hg) (extend_symm hf) t
      (sample_same hn hm agree) ⟨i, (hi.trans_lt hn).trans_le hk.1⟩
      ⟨j, (hj.trans_lt hn).trans_le hk.1⟩ hi hj

end Arrivals

#print axioms Arrivals.Unrestricted
#print axioms Arrivals.global_of_finite
