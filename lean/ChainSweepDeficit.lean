import ChainSweepCycles

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config

variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V]
variable {F : Config k V} {σ : Fin k → Fin k} {Y : Entry k V}

def weight (F : Config k V) (Y : Entry k V) (i j : Fin k) :=
  F.π i (Y.first i) + F.len (Y.first i) (Y.last j) - F.π j (Y.last j)

theorem weight_sum (hs : Cycle σ) (e : ∀ i ∈ moved σ, F.Ends Y i) :
    ∑ i ∈ moved σ, F.weight Y i (σ i) = F.deficit σ Y := by
  have hr := hs.reindex 1 (fun i => F.π i (Y.last i))
  simp only [Function.iterate_one] at hr
  have he : (∑ i ∈ moved σ, F.len (Y.first i) (Y.last i)) =
      ∑ i ∈ moved σ, (F.π i (Y.last i) - F.π i (Y.first i)) :=
    Finset.sum_congr rfl fun i hi => (e i hi).len
  unfold weight deficit
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, he,
    Finset.sum_sub_distrib, hr]
  linarith

/-- Charge the length of the switch at stage t to the starting potential.
The intermediate balance telescopes across ordered configurations. -/
theorem balance_step (hs : Cycle σ) (t : ℕ) (e : ∀ i ∈ moved σ, F.Ends Y i) :
    F.balance σ t Y.first ≤ F.deficit σ Y + F.balance σ (t+1) Y.last := by
  rw [← weight_sum hs e, ← hs.reindex t (fun i => F.weight Y i (σ i))]
  unfold balance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Function.iterate_succ_apply']
  unfold weight p
  linarith only [F.le_len i (Y.first (σ^[t] i)) (Y.last (σ (σ^[t] i)))]

theorem telescope (hs : Cycle σ) (t : ℕ) (l : List (Entry k V))
    (e : ∀ Z ∈ Y :: l, ∀ i ∈ moved σ, F.Ends Z i)
    (o : (Y :: l).Pairwise (F.Follows σ))
    (n : t + (Y :: l).length = (moved σ).card) :
    F.balance σ t Y.first ≤ ((Y :: l).map (F.deficit σ)).sum := by
  induction l generalizing t Y with
  | nil =>
    have endZero : F.balance σ (t+1) Y.last = 0 := by
      change t + 1 = (moved σ).card at n
      rw [n]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hs.period i hi]
      exact sub_self _
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, endZero, add_zero]
      using balance_step hs t (e Y (List.mem_cons_self ..))
  | cons Z l ih =>
    have ey := e Y (List.mem_cons_self ..)
    have rest : ∀ W ∈ Z :: l, ∀ i ∈ moved σ, F.Ends W i :=
      fun W hW => e W (List.mem_cons_of_mem _ hW)
    obtain ⟨ord, tail⟩ := List.pairwise_cons.mp o
    have gap := balance_gap hs (t+1) ey (rest Z (List.mem_cons_self ..))
      (ord Z (List.mem_cons_self ..))
    have recBound := ih (Y := Z) (t+1) rest tail (by simp only [List.length_cons] at *; omega)
    rw [List.map_cons, List.sum_cons]
    exact (balance_step hs t ey).trans (add_le_add le_rfl (gap.trans recBound))

/-- CQW Lemma 7.2, including the sum inequality, for a list in common chain order. -/
theorem deficit_sum_nonneg (hs : Cycle σ) (l : List (Entry k V))
    (e : ∀ Z ∈ l, ∀ i ∈ moved σ, F.Ends Z i)
    (o : l.Pairwise (F.Follows σ)) (n : l.length = (moved σ).card) :
    0 ≤ (l.map (F.deficit σ)).sum := by
  cases l with
  | nil => simp
  | cons Y l =>
    have b := telescope hs 0 l e o (by rw [zero_add, n])
    simpa [balance, p] using b

private theorem negative_list (l : List (Entry k V))
    (h : ∀ Z ∈ l, F.Cheaper σ Z) (hne : 0 < l.length) :
    (l.map (F.deficit σ)).sum < 0 := by
  induction l with
  | nil => simp at hne
  | cons Y l ih =>
    rw [List.map_cons, List.sum_cons]
    have hy := (h Y (List.mem_cons_self ..)).2
    by_cases hem : l = []
    · simpa [hem] using hy
    have tail := ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ))
      (List.length_pos_iff.mpr hem)
    linarith only [hy, tail]

theorem no_repeat (hs : Cycle σ) (l : List (Entry k V))
    (h : ∀ Z ∈ l, F.Cheaper σ Z) (o : l.Pairwise (F.Follows σ)) :
    l.length < (moved σ).card := by
  by_contra! hle
  let r := l.take (moved σ).card
  have hr : r.length = (moved σ).card := by simp only [r, List.length_take, min_eq_left hle]
  have hn : ∀ Z ∈ r, F.Cheaper σ Z := fun Z hZ => h Z (List.mem_of_mem_take hZ)
  have hp := hs.two
  exact (not_lt_of_ge (deficit_sum_nonneg hs r (fun Z hZ => (hn Z hZ).1) o.take hr))
    (negative_list r hn (by omega))

end ChainSweep.Config

#print axioms ChainSweep.Config.weight_sum
#print axioms ChainSweep.Config.deficit_sum_nonneg
#print axioms ChainSweep.Config.no_repeat
