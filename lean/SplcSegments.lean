import SplcSchedule

/-! Summation by parts for the personal curves, followed by the search
statement with each buyer's original segment lengths and slopes. -/
namespace SplcMarket.Schedule

variable {m : ℕ}

theorem by_parts (l s : Fin m → ℚ) (hl : ∀ k, 0 ≤ l k) (x : ℝ) (hx : 0 ≤ x) :
    (∑ k, (s k : ℝ) * front (fun t => (l t : ℝ)) x k) =
    ∑ k, ((s k - marginal s (k.val+1) : ℚ) : ℝ) * min x (running l (k.val+1)) := by
  let F := fun a => (running l a : ℝ)
  let H := fun a => (marginal s a : ℝ) * min x (F a)
  have hF : Monotone F := fun _ _ h => Rat.cast_le.mpr (running_mono hl h)
  have hz : F 0 = 0 := by simp [F,running_zero]
  have hw : (fun k => (l k : ℝ)) = (fun k : Fin m => F (k.val+1)-F k.val) := by
    funext k
    simp [F,running_step]
  have he : ∀ k : Fin m, (s k : ℝ) * front (fun t => (l t : ℝ)) x k -
      ((s k - marginal s (k.val+1) : ℚ) : ℝ) * min x (running l (k.val+1)) =
      H (k.val+1) - H k.val := by
    intro k
    rw [hw,levels_front F hF hz]
    simp only [H,marginal_at,Rat.cast_sub,F]
    ring
  -- The left boundary term vanishes for nonnegative levels.
  have h₁ : H m = 0 := by simp [H,marginal_end]
  have h₀ : H 0 = 0 := by simp [H,hz,min_eq_right hx]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_congr rfl (fun k _ => he k),
    increments,h₁,h₀,sub_zero]

variable {I J : Type} [Fintype I] [Fintype J] (S : Schedule I J m)

noncomputable def utility (i : I) (x : J → ℝ) :=
  ∑ j, ∑ k, (S.rate i j k : ℝ) * front (fun t => (S.len i j t : ℝ)) (x j) k

def Equilibrium (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ (S.B : ℝ)) ∧ (∑ j, x j) ≤ (S.B : ℝ) + ε ∧
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, charge (p i) x ≤ S.budget i) ∧
  (∀ i (y : J → ℝ), (∀ j, 0 ≤ y j ∧ y j ≤ (S.B : ℝ)) → charge (p i) y ≤ S.budget i →
    S.utility i y ≤ S.utility i x + ε) ∧
  (∀ j, ∑ i, p i j ≤ 1) ∧ (∀ j, x j * (1 - ∑ i, p i j) ≤ ε)

variable {S}

theorem Valid.utility_eq (h : S.Valid) (i : I) {x : J → ℝ} (hx : ∀ j, 0 ≤ x j) :
    S.utility i x = S.pieces.value i x := by
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Pieces.component,pieces,Rat.cast_zero,zero_mul,zero_add]
    using by_parts (S.len i j) (S.rate i j) (h.lengths i j) (x j) (hx j)

theorem Valid.equivalent (h : S.Valid) (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) :
    S.pieces.Feasible ε x p ↔ S.Equilibrium ε x p := by
  constructor
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [h.utility_eq i (fun j => (hy j).1),h.utility_eq i (fun j => (hx j).1)]
    exact hd i y hy hb
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [← h.utility_eq i (fun j => (hy j).1),← h.utility_eq i (fun j => (hx j).1)]
    exact hd i y hy hb

variable [Nonempty I] [Nonempty J]

/-- Totality and exact verification, starting at buyer-specific segments. -/
theorem Valid.search (h : S.Valid) {ε : ℚ} (he : 0 < ε) :
    (∃ x p, S.pieces.verify ε x p = true) ∧
    ∀ x p, S.pieces.verify ε x p = true ↔
      S.Equilibrium ε (fun j => x j) (fun i j => p i j) ∧ S.pieces.Size ε x p := by
  refine ⟨h.pieces_valid.totality he,?_⟩
  intro x p
  rw [h.pieces_valid.verify_iff,h.equivalent]

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.by_parts
#print axioms SplcMarket.Schedule.utility
#print axioms SplcMarket.Schedule.Equilibrium
#print axioms SplcMarket.Schedule.Valid.utility_eq
#print axioms SplcMarket.Schedule.Valid.equivalent
#print axioms SplcMarket.Schedule.Valid.search
