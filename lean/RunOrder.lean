import RunBasic

namespace RunLength
open Finset

private theorem rank_exists {β : Type*} [LinearOrder β] (f : ℕ → β) (n : ℕ) :
    ∃ s : ℕ → ℤ, ∀ i j : ℕ, i ≤ n → j ≤ n → (s i < s j ↔ f i < f j) := by
  let small := fun i => (range (n+1)).filter (fun k => f k < f i)
  let s := fun i => (↑(small i).card : ℤ)
  have strict : ∀ i j, i ≤ n → f i < f j → s i < s j := by
    intro i j hi hij
    apply Int.ofNat_lt.mpr
    apply card_lt_card
    constructor
    · intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk, lt_trans hki hij⟩
    · intro sub
      have h : i ∈ small j := mem_filter.mpr ⟨mem_range.mpr (by omega), hij⟩
      exact lt_irrefl _ (mem_filter.mp (sub h)).2
  refine ⟨s, fun i j hi hj => ⟨?_, strict i j hi⟩⟩
  intro h
  rcases lt_trichotomy (f i) (f j) with h' | h' | h'
  · exact h'
  · have heq : small i = small j := by simp only [small, h']
    exact False.elim (ne_of_lt h (by simp only [s, heq]))
  · exact False.elim (not_lt_of_ge (strict j i hj h').le h)

/-- Code each letter by a chosen occurrence, then rank the finite suffix lists. -/
theorem suffix_order {α : Type*} (w : ℕ → α) (n : ℕ) :
    ∃ s : ℕ → ℤ, SuffixOrder w n s := by
  let code := fun i => Function.invFun w (w i)
  have decode (i : ℕ) : w (code i) = w i := Function.invFun_eq ⟨i, rfl⟩
  let f := fun i => (List.range' i (n-i)).map code
  have cons (i : ℕ) (hi : i < n) : f i = code i :: f (i+1) := by
    unfold f
    rw [show n-i = n-(i+1)+1 by omega, List.range'_succ, List.map_cons]
  obtain ⟨s, rank⟩ := rank_exists f n
  have head (i j : ℕ) (hi : i < n) (hj : j < n) (h : s i < s j) : code i ≤ code j := by
    have hf := (rank i j hi.le hj.le).mp h
    rw [cons i hi, cons j hj, List.cons_lt_cons_iff] at hf
    exact hf.elim (fun h => h.le) (fun h => h.1.le)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    have h : f i = f j := by
      apply le_antisymm
      · exact le_of_not_gt (fun h => (ne_of_lt ((rank j i hj hi).mpr h)) heq.symm)
      · exact le_of_not_gt (fun h => (ne_of_lt ((rank i j hi hj).mpr h)) heq)
    have hlen := congrArg List.length h
    simp only [f, List.length_map, List.length_range'] at hlen
    omega
  · intro i j hi hj hw
    have hc : code i = code j := congrArg (Function.invFun w) hw
    rw [rank i j hi.le hj.le, rank (i+1) (j+1) hi hj, cons i hi, cons j hj,
      List.cons_lt_cons_iff, hc]
    simp
  · intro i j k hi hj hk hij hjk hw
    have hc : code i = code k := congrArg (Function.invFun w) hw
    have heq := le_antisymm (head i j hi hj hij) ((head j k hj hk hjk).trans hc.ge)
    exact (decode i).symm.trans ((congrArg w heq).trans (decode j))

theorem reverse_order {α : Type*} {w : ℕ → α} {n : ℕ} {s : ℕ → ℤ}
    (h : SuffixOrder w n s) : SuffixOrder w n (fun i => -s i) where
  sep i j hi hj heq := h.sep i j hi hj (neg_injective heq)
  cancel i j hi hj hw := by
    simp only [neg_lt_neg_iff]
    exact h.cancel j i hj hi hw.symm
  between i j k hi hj hk hij hjk hw :=
    hw.trans (h.between k j i hk hj hi (neg_lt_neg_iff.mp hjk) (neg_lt_neg_iff.mp hij) hw.symm)

end RunLength
