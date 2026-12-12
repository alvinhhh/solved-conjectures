import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

namespace BinomialRows.Cubic

def Walk {α σ : Type*} (edge : ℕ → σ → α → σ → Prop) (k : ℕ) (a : σ)
    (w : List α) (b : σ) : Prop :=
  match w with
  | [] => a = b
  | c :: cs => ∃ d, edge k a c d ∧ Walk edge (k + 1) d cs b

def LayerAccepts {α σ : Type*} (edge : ℕ → σ → α → σ → Prop)
    (start finish : Set σ) (w : List α) : Prop :=
  ∃ a ∈ start, ∃ b ∈ finish, Walk edge 0 a w b

private lemma walk_append {α σ : Type*} (edge : ℕ → σ → α → σ → Prop)
    (k : ℕ) (a : σ) (x y : List α) (b : σ) :
    Walk edge k a (x ++ y) b ↔ ∃ q, Walk edge k a x q ∧ Walk edge (k + x.length) q y b := by
  induction x generalizing k a with
  | nil => simp [Walk]
  | cons c cs ih =>
    simp only [List.cons_append, Walk, List.length_cons]
    rw [show k + (cs.length + 1) = k + 1 + cs.length by omega]
    constructor
    · rintro ⟨d, hd, h⟩
      obtain ⟨q, hq, hb⟩ := (ih (k + 1) d).mp h
      exact ⟨q, ⟨d, hd, hq⟩, hb⟩
    · rintro ⟨q, ⟨d, hd, hq⟩, hb⟩
      exact ⟨d, hd, (ih (k + 1) d).mpr ⟨q, hq, hb⟩⟩

theorem layer_separates {α ι σ : Type*} [Fintype ι]
    (edge : ℕ → σ → α → σ → Prop) (start finish : Set σ) (k : ℕ) (V : Finset σ)
    (x y : ι → List α) (hlen : ∀ i, (x i).length = k)
    (hV : ∀ a ∈ start, ∀ w : List α, w.length = k → ∀ b, Walk edge 0 a w b → b ∈ V)
    (diag : ∀ i, LayerAccepts edge start finish (x i ++ y i))
    (off : ∀ i j, i ≠ j → ¬ LayerAccepts edge start finish (x i ++ y j) ∨
      ¬ LayerAccepts edge start finish (x j ++ y i)) :
    Fintype.card ι ≤ V.card := by
  have split (i : ι) : ∃ q : V, (∃ a ∈ start, Walk edge 0 a (x i) q) ∧
      (∃ b ∈ finish, Walk edge k q (y i) b) := by
    obtain ⟨a, ha, b, hb, hw⟩ := diag i
    rw [walk_append, Nat.zero_add, hlen i] at hw
    obtain ⟨q, hx, hy⟩ := hw
    exact ⟨⟨q, hV a ha _ (hlen i) q hx⟩, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
  choose q hx hy using split
  have splice (i j : ι) (h : q i = q j) : LayerAccepts edge start finish (x i ++ y j) := by
    obtain ⟨a, ha, hprefix⟩ := hx i
    obtain ⟨b, hb, hsuffix⟩ := hy j
    refine ⟨a, ha, b, hb, ?_⟩
    rw [walk_append, Nat.zero_add, hlen i]
    exact ⟨q i, hprefix, h.symm ▸ hsuffix⟩
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective q
  intro i j hij
  by_contra h
  exact (off i j h).elim (fun hn => hn (splice i j hij)) (fun hn => hn (splice j i hij.symm))

end BinomialRows.Cubic
