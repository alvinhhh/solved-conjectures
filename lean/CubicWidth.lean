import Mathlib.Computability.NFA

namespace BinomialRows.Cubic

private theorem accepts_split {α σ : Type*} (M : NFA α σ) (x y : List α) :
    x ++ y ∈ M.accepts ↔ ∃ q ∈ M.eval x, y ∈ M.acceptsFrom {q} := by
  rw [M.mem_accepts]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [M.evalFrom_append, M.mem_evalFrom_iff_exists] at h
    obtain ⟨q, hq, hqs⟩ := h
    exact ⟨q, hq, M.mem_acceptsFrom.mpr ⟨s, hs, hqs⟩⟩
  · rintro ⟨q, hq, hy⟩
    obtain ⟨s, hs, hqs⟩ := M.mem_acceptsFrom.mp hy
    refine ⟨s, hs, ?_⟩
    rw [M.evalFrom_append]
    exact M.mem_evalFrom_iff_exists.mpr ⟨q, hq, hqs⟩

theorem nfa_separates {α ι σ : Type*} [Fintype ι] [Fintype σ] (M : NFA α σ)
    (x y : ι → List α) (diag : ∀ a, x a ++ y a ∈ M.accepts)
    (off : ∀ a b, a ≠ b → x a ++ y b ∉ M.accepts ∨ x b ++ y a ∉ M.accepts) :
    Fintype.card ι ≤ Fintype.card σ := by
  choose q hprefix hsuffix using fun a => (accepts_split M (x a) (y a)).mp (diag a)
  apply Fintype.card_le_of_injective q
  intro a b heq
  by_contra hab
  rcases off a b hab with hab' | hba'
  · exact hab' ((accepts_split M _ _).mpr ⟨q a, hprefix a, heq.symm ▸ hsuffix b⟩)
  · exact hba' ((accepts_split M _ _).mpr ⟨q b, hprefix b, heq ▸ hsuffix a⟩)

theorem dfa_separates {α ι σ : Type*} [Fintype ι] [Fintype σ] (M : DFA α σ)
    (x y : ι → List α) (diag : ∀ a, x a ++ y a ∈ M.accepts)
    (off : ∀ a b, a ≠ b → x a ++ y b ∉ M.accepts ∨ x b ++ y a ∉ M.accepts) :
    Fintype.card ι ≤ Fintype.card σ := by
  apply nfa_separates M.toNFA x y
  · rwa [M.toNFA_correct]
  · rwa [M.toNFA_correct]

end BinomialRows.Cubic
