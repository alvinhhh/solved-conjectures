import ChainSweepPaths
import ChainSweepDeficit

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config

variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V]
variable {F : Config k V} {X : Finset V} {A : Set (Fin k)} {i : Fin k}
variable {Y : Entry k V} {B : Finset (Fin k)}

theorem choose_ends (hs : ∀ i ∈ B, F.Meets X i) (hb : B.Nonempty) :
    ∃ Y : Entry k V, Y.set = X ∧ ∀ i ∈ B, F.Ends Y i := by
  classical
  obtain ⟨j, hj⟩ := hb
  obtain ⟨v, _, _⟩ := hs j hj
  let chainSet := fun i => X.filter fun x => F.chain x = i
  have ne : ∀ i ∈ B, (chainSet i).Nonempty := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := hs i hi
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  let f := fun i => if h : i ∈ B then (chainSet i).min' (ne i h) else v
  let e := fun i => if h : i ∈ B then (chainSet i).max' (ne i h) else v
  refine ⟨⟨X, f, e⟩, rfl, fun i hi => ?_⟩
  have hf : f i ∈ chainSet i := by
    rw [show f i = (chainSet i).min' (ne i hi) from dite_eq_left hi]
    exact Finset.min'_mem _ _
  have he : e i ∈ chainSet i := by
    rw [show e i = (chainSet i).max' (ne i hi) from dite_eq_left hi]
    exact Finset.max'_mem _ _
  obtain ⟨fx, fi⟩ := Finset.mem_filter.mp hf
  obtain ⟨ex, ei⟩ := Finset.mem_filter.mp he
  refine ⟨fx, fi, ex, ei, ?_⟩
  intro x hx hxi
  have hmem : x ∈ chainSet i := Finset.mem_filter.mpr ⟨hx, hxi⟩
  change f i ≤ x ∧ x ≤ e i
  simp only [f, e, dite_eq_left hi]
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

theorem len_of_own {x y : V} (h : ∀ j, F.p i j x ≤ F.p i j y) :
    F.len x y = F.π i y - F.π i x := by
  refine le_antisymm ?_ (F.le_len i x y)
  obtain ⟨j, hj⟩ := F.len_attained x y
  have m := h j
  unfold p at m
  linarith only [m, hj]

theorem Ends.range_len (endpts : F.Ends Y i) {v : V} (hv : F.InRange Y.set i v) :
    F.len (Y.first i) v = F.π i v - F.π i (Y.first i) ∧
    F.len v (Y.last i) = F.π i (Y.last i) - F.π i v := by
  obtain ⟨x, hx, hxi, xv, y, hy, hyi, vy⟩ := hv
  have fx := (endpts.2.2.2.2 x hx hxi).1
  have ye := (endpts.2.2.2.2 y hy hyi).2
  refine ⟨len_of_own (fun j => (F.own_mono endpts.2.1 hxi fx j).trans (xv.1 j)), ?_⟩
  exact len_of_own (fun j => le_trans (vy.1 j) (F.own_mono hyi endpts.2.2.2.1 ye j))

/-- The lower envelope of the offset lengths has both selector properties,
including agreement on enclosed vertices away from the chain itself. -/
theorem selector_of_offsets (hb : B.Nonempty) (endpts : ∀ i ∈ B, F.Ends Y i)
    (active : ∀ i ∈ A, F.Meets Y.set i → i ∈ B)
    (θ : Fin k → ℝ) (off : ∀ i ∈ B, ∀ j ∈ B, θ j ≤ θ i + F.weight Y i j) :
    F.Selector Y.set A := by
  let g := fun v i => F.π i (Y.first i) + θ i + F.len (Y.first i) v
  let L := fun v => B.inf' hb (g v)
  have upper : ∀ v i, i ∈ B → L v ≤ g v i :=
    fun v _ hi => Finset.inf'_le (g v) hi
  have hit : ∀ v, ∃ i ∈ B, L v = g v i :=
    fun v => Finset.exists_mem_eq_inf' hb (g v)
  refine ⟨L, θ, ?_, ?_⟩
  · intro x _ y _
    obtain ⟨i, hi, eq⟩ := hit x
    have hy := upper y i hi
    unfold g at eq hy
    linarith only [eq, hy, F.len_triangle (Y.first i) x y]
  · intro j hj v _ h
    have hB : j ∈ B := by
      obtain ⟨x, hx, hxi, _⟩ := h
      exact active j hj ⟨x, hx, hxi⟩
    obtain ⟨first, last⟩ := (endpts j hB).range_len h
    apply le_antisymm
    · have bound := upper v j hB
      unfold g at bound
      linarith only [bound, first]
    · obtain ⟨i, hi, eq⟩ := hit v
      have hθ := off i hi j hB
      unfold weight at hθ
      unfold g at eq
      linarith only [hθ, eq, last, F.len_triangle (Y.first i) v (Y.last j)]

/-- CQW Lemma 7.1, derived from finite simple-path minimization. -/
theorem selector_criterion (F : Config k V) : F.SelectorCriterion := by
  classical
  intro X A hn
  let B := Finset.univ.filter fun i => i ∈ A ∧ F.Meets X i
  have active : ∀ i ∈ A, F.Meets X i → i ∈ B :=
    fun i hi hm => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hm⟩
  by_cases hB : B.Nonempty
  · obtain ⟨Y, eq, ends⟩ := choose_ends (F := F) (X := X)
      (fun i hi => (Finset.mem_filter.mp hi).2.2) hB
    have loop : ∀ i ∈ B, F.weight Y i i = 0 := by
      intro i hi
      unfold weight
      linarith only [(ends i hi).len]
    have quiet : ∀ σ, Cycle σ → (∀ x ∈ moved σ, x ∈ B) →
        0 ≤ ∑ x ∈ moved σ, F.weight Y x (σ x) := by
      intro σ cyc sub
      have e := fun i hi => ends i (sub i hi)
      rw [weight_sum cyc e]
      exact le_of_not_gt (fun neg => hn ⟨σ, Y, eq, cyc,
        fun i hi => (Finset.mem_filter.mp (sub i hi)).2.1, e, neg⟩)
    obtain ⟨θ, off⟩ := offsets B (F.weight Y) loop quiet
    rw [← eq]
    exact selector_of_offsets hB ends (fun i hi hm => active i hi (eq ▸ hm)) θ off
  · refine ⟨F.π 0, fun _ => 0, fun x _ y _ => F.le_len 0 x y, ?_⟩
    rintro i hi v _ ⟨x, hx, hxi, _⟩
    exact (hB ⟨i, active i hi ⟨x, hx, hxi⟩⟩).elim

end ChainSweep.Config

#print axioms ChainSweep.Config.Ends.range_len
#print axioms ChainSweep.Config.selector_of_offsets
#print axioms ChainSweep.Config.selector_criterion
