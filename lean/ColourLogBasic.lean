import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Recolouring sequences on the subgraph induced by a finite vertex set `W`.
A move is a pair (vertex, new colour); a sequence is a list of moves.
-/
namespace ColourFormal
open Classical

variable {V C : Type*} (G : SimpleGraph V) (L : V → Finset C)

/-- Neighbours of `v` in `W`. -/
noncomputable def nb (W : Finset V) (v : V) : Finset V := W.filter (fun u => G.Adj v u)
/-- Degree of `v` into `W`. -/
noncomputable def dg (W : Finset V) (v : V) : ℕ := (nb G W v).card

variable {G} in
@[simp] theorem mem_nb {W : Finset V} {v u : V} : u ∈ nb G W v ↔ u ∈ W ∧ G.Adj v u := by
  simp [nb]

theorem dg_mono {W W' : Finset V} (h : W ⊆ W') (v : V) : dg G W v ≤ dg G W' v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem dg_sdiff {W H : Finset V} (h : H ⊆ W) (v : V) :
    dg G (W \ H) v + dg G H v = dg G W v := by
  unfold dg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u; simp only [Finset.mem_union, mem_nb, Finset.mem_sdiff]
    constructor
    · rintro (h1 | h1)
      · exact ⟨h1.1.1, h1.2⟩
      · exact ⟨h h1.1, h1.2⟩
    · intro h1
      by_cases hu : u ∈ H
      · exact Or.inr ⟨hu, h1.2⟩
      · exact Or.inl ⟨⟨h1.1, hu⟩, h1.2⟩
  · rw [Finset.disjoint_left]; intro u; simp only [mem_nb, Finset.mem_sdiff]; tauto

/-- `f` is a proper `L`-colouring of the graph induced by `W`. -/
def Proper (W : Finset V) (f : V → C) : Prop :=
  (∀ v ∈ W, f v ∈ L v) ∧ ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → f u ≠ f v

/-- All moves are legal: vertex in `W`, colour in its list, colour absent from its neighbours. -/
def Valid (W : Finset V) : (V → C) → List (V × C) → Prop
  | _, [] => True
  | f, (x, c) :: l => (x ∈ W ∧ c ∈ L x ∧ ∀ u ∈ W, G.Adj x u → f u ≠ c) ∧
      Valid W (Function.update f x c) l

/-- Final colouring. -/
noncomputable def run : (V → C) → List (V × C) → (V → C)
  | f, [] => f
  | f, (x, c) :: l => run (Function.update f x c) l

/-- Number of moves of `v`. -/
noncomputable def cnt (v : V) (l : List (V × C)) : ℕ := l.countP (fun q => decide (q.1 = v))

@[simp] theorem cnt_nil (v : V) : cnt v ([] : List (V × C)) = 0 := rfl
theorem cnt_cons (v x : V) (c : C) (l : List (V × C)) :
    cnt v ((x, c) :: l) = cnt v l + if x = v then 1 else 0 := by
  simp [cnt, List.countP_cons]
theorem cnt_append (v : V) (l l' : List (V × C)) : cnt v (l ++ l') = cnt v l + cnt v l' := by
  simp [cnt, List.countP_append]
theorem run_append (f : V → C) (l l' : List (V × C)) : run f (l ++ l') = run (run f l) l' := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => obtain ⟨x, c⟩ := a; simp [run, ih]

variable {G L}

theorem valid_append {W : Finset V} {f : V → C} {l l' : List (V × C)}
    (h : Valid G L W f l) (h' : Valid G L W (run f l) l') : Valid G L W f (l ++ l') := by
  induction l generalizing f with
  | nil => exact h'
  | cons a l ih => obtain ⟨x, c⟩ := a; exact ⟨h.1, ih h.2 h'⟩

theorem Proper.update {W : Finset V} {f : V → C} (hf : Proper G L W f) {x : V} {c : C}
    (hc : c ∈ L x) (h : ∀ u ∈ W, G.Adj x u → f u ≠ c) :
    Proper G L W (Function.update f x c) := by
  constructor
  · intro v hv
    by_cases hx : v = x
    · subst hx; simpa using hc
    · simpa [hx] using hf.1 v hv
  · intro u hu v hv huv
    by_cases h1 : u = x
    · subst h1
      have h2 : v ≠ u := huv.ne'
      simpa [h2] using (h v hv huv).symm
    · by_cases h2 : v = x
      · subst h2; simpa [h1] using h u hu huv.symm
      · simpa [h1, h2] using hf.2 u hu v hv huv

theorem Valid.proper {W : Finset V} {f : V → C} {l : List (V × C)}
    (h : Valid G L W f l) (hf : Proper G L W f) : Proper G L W (run f l) := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih => obtain ⟨x, c⟩ := a; exact ih h.2 (hf.update h.1.2.1 h.1.2.2)

theorem run_eq_of_cnt {f : V → C} {l : List (V × C)} {v : V} (h : cnt v l = 0) :
    run f l v = f v := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, c⟩ := a
    rw [cnt_cons] at h
    have hx : x ≠ v := by intro hx; simp [hx] at h
    simp only [run]
    rw [ih (by omega)]
    simp [hx.symm]

theorem Valid.cnt_eq_zero {W : Finset V} {f : V → C} {l : List (V × C)}
    (h : Valid G L W f l) {v : V} (hv : v ∉ W) : cnt v l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, c⟩ := a
    rw [cnt_cons, ih h.2]
    have : x ≠ v := by rintro rfl; exact hv h.1.1
    simp [this]

theorem Proper.mono {W W' : Finset V} (h : W' ⊆ W) {f : V → C} (hf : Proper G L W f) :
    Proper G L W' f :=
  ⟨fun v hv => hf.1 v (h hv), fun u hu v hv => hf.2 u (h hu) v (h hv)⟩

theorem Proper.congr {W : Finset V} {f g : V → C} (hf : Proper G L W f)
    (h : ∀ v ∈ W, g v = f v) : Proper G L W g :=
  ⟨fun v hv => by rw [h v hv]; exact hf.1 v hv,
   fun u hu v hv huv => by rw [h u hu, h v hv]; exact hf.2 u hu v hv huv⟩

end ColourFormal

#print axioms ColourFormal.nb
#print axioms ColourFormal.dg
#print axioms ColourFormal.mem_nb
#print axioms ColourFormal.dg_mono
#print axioms ColourFormal.dg_sdiff
#print axioms ColourFormal.Proper
#print axioms ColourFormal.Valid
#print axioms ColourFormal.run
#print axioms ColourFormal.cnt
#print axioms ColourFormal.cnt_nil
#print axioms ColourFormal.cnt_cons
#print axioms ColourFormal.cnt_append
#print axioms ColourFormal.run_append
#print axioms ColourFormal.valid_append
#print axioms ColourFormal.Proper.update
#print axioms ColourFormal.Valid.proper
#print axioms ColourFormal.run_eq_of_cnt
#print axioms ColourFormal.Valid.cnt_eq_zero
#print axioms ColourFormal.Proper.mono
#print axioms ColourFormal.Proper.congr
