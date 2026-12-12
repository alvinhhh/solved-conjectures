import CubicFamily
import CubicLayer
import CubicWidth

/-! A common lower bound for the distinguishing rows, the states of an
automaton tested only at length n, and the vertices of a single layer. -/
namespace BinomialRows.Cubic

variable {α σ : Type*} [LinearOrder α]

/-- Agreement is required only on singletons and on nonminimal words
of the given length. Both the singleton and least languages qualify. -/
def Between (n : ℕ) (L : List α → Prop) : Prop :=
  ∀ w, w.length = n → (Single w → L w) ∧ (L w → Least 3 w)

theorem between_least (n : ℕ) : Between n (Least 3 (α := α)) :=
  fun _ _ => ⟨single_least, id⟩

theorem between_single (n : ℕ) : Between n (Single (α := α)) :=
  fun _ _ => ⟨id, single_least⟩

variable [Fintype α]

theorem separate (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n)
    {L : List α → Prop} (h : Between n L) :
    ∃ x y : Family n → List α,
      (∀ a, (x a).length = cut n) ∧
      (∀ a b, (x a ++ y b).length = n) ∧
      (∀ a, L (x a ++ y a)) ∧
      ∀ a b, a ≠ b → ¬ L (x a ++ y b) ∨ ¬ L (x b ++ y a) := by
  obtain ⟨x,y,hx,hl,hd,ho⟩ := fooling_family hq n hn
  refine ⟨x,y,hx,hl,fun a => (h _ (hl a a)).1 (hd a),?_⟩
  intro a b hab
  exact (ho a b hab).imp (mt (h _ (hl a b)).2) (mt (h _ (hl b a)).2)

theorem cubic_layer (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n)
    (edge : ℕ → σ → α → σ → Prop) (start finish : Set σ)
    (V : Finset σ)
    (hv : ∀ a ∈ start, ∀ w : List α, w.length = cut n → ∀ b, Walk edge 0 a w b → b ∈ V)
    (h : Between n (LayerAccepts edge start finish)) :
    n^3 ≤ (128 * 160^3) * V.card := by
  obtain ⟨x,y,hx,_,hd,ho⟩ := separate hq n hn h
  exact (family_size n hn).trans (Nat.mul_le_mul_left _
    (layer_separates edge start finish (cut n) V x y hx hv hd ho))

theorem cubic_nfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n)
    (M : NFA α σ) (h : Between n (fun w => w ∈ M.accepts)) :
    n^3 ≤ (128 * 160^3) * Fintype.card σ := by
  obtain ⟨x,y,_,_,hd,ho⟩ := separate hq n hn h
  exact (family_size n hn).trans (Nat.mul_le_mul_left _ (nfa_separates M x y hd ho))

theorem cubic_dfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n)
    (M : DFA α σ) (h : ∀ w, w.length ≤ n → (w ∈ M.accepts ↔ Least 3 w)) :
    n^3 ≤ (128 * 160^3) * Fintype.card σ := by
  have hb : Between n (fun w => w ∈ M.accepts) := by
    intro w hw
    exact ⟨fun hs => (h w hw.le).mpr (single_least hs), (h w hw.le).mp⟩
  obtain ⟨x,y,_,_,hd,ho⟩ := separate hq n hn hb
  exact (family_size n hn).trans (Nat.mul_le_mul_left _ (dfa_separates M x y hd ho))

theorem cubic_language_rows (hq : 2 ≤ Fintype.card α) (H t : ℕ)
    (ht : 323 ≤ min t (H-t)) {L : List α → Prop} (h : Between (min t (H-t)) L) :
    (min t (H-t))^3 ≤ (128 * 160^3) * languageRows L H t := by
  obtain ⟨x,y,_,hl,hd,ho⟩ := separate hq _ ht h
  refine (family_size _ ht).trans (Nat.mul_le_mul_left _
    (row_separates L H t x y ?_ ?_ hd ho))
  · intro i
    have hlen := hl i i
    rw [List.length_append] at hlen
    omega
  · intro i
    have hlen := hl i i
    rw [List.length_append] at hlen
    omega

theorem cubic_rows (hq : 2 ≤ Fintype.card α) (H t : ℕ) (ht : 323 ≤ min t (H-t)) :
    (min t (H-t))^3 ≤ (128 * 160^3) * rowCount α 3 H t :=
  cubic_language_rows hq H t ht (between_least _)

theorem cubic_single_rows (hq : 2 ≤ Fintype.card α) (H t : ℕ) (ht : 323 ≤ min t (H-t)) :
    (min t (H-t))^3 ≤ (128 * 160^3) * languageRows (Single (α := α)) H t :=
  cubic_language_rows hq H t ht (between_single _)

theorem cubic_single_dfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (n : ℕ) (hn : 323 ≤ n)
    (M : DFA α σ) (h : ∀ w, w.length ≤ n → (w ∈ M.accepts ↔ Single w)) :
    n^3 ≤ (128 * 160^3) * Fintype.card σ := by
  have hb : Between n (fun w => w ∈ M.accepts) := by
    intro w hw
    exact ⟨(h w hw.le).mpr, fun hm => single_least ((h w hw.le).mp hm)⟩
  obtain ⟨x,y,_,_,hd,ho⟩ := separate hq n hn hb
  exact (family_size n hn).trans (Nat.mul_le_mul_left _ (dfa_separates M x y hd ho))

end BinomialRows.Cubic
