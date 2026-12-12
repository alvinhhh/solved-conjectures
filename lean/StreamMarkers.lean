import StreamWords
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting reference letters without choosing an order for each gap. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {α : Type*} [LinearOrder α] [Fintype α] {z : α}
  {n d : ℕ} {R : Other z → ℕ → ℕ} {w : List α}

structure StreamWord (z : α) (n d : ℕ) (R : Other z → ℕ → ℕ) (w : List α) : Prop where
  refs : w.count z = n+1
  least : Least (d+2) w
  track : ∀ j : Other z, Follows z j.val (R j) w
  start : ∀ j, R j 0 = 0
  slope : ∀ j i l, i ≤ l → l ≤ n → R j l ≤ R j i + 3*(l-i)

theorem make_stream (z : α) (n d : ℕ) (R : Other z → ℕ → ℕ)
    (f : Other z → ℕ → ℝ) (hd : 1 ≤ d)
    (hf : ∀ j, Span d (fun u : List α => f j (u.count z)))
    (lo : ∀ j i, (R j i : ℝ) < f j i) (hi : ∀ j i, f j i < R j i + 1)
    (h0 : ∀ j, R j 0 = 0) (hm : ∀ j, Monotone (R j))
    (hs : ∀ j i l, i ≤ l → l ≤ n → R j l ≤ R j i + 3*(l-i)) :
    ∃ w, StreamWord z n d R w := by
  obtain ⟨w,hz,_,hw⟩ := make_word R h0 hm (n+1)
  obtain ⟨v,he,hl⟩ := least_equivalent (k:=d+2) (by omega) w
  refine ⟨v,?_,hl,fun j => recover z j.val _ (f j) hd (hf j) (lo j) (hi j) he (hw j),h0,hs⟩
  rw [← hz,← occ_one,← occ_one]
  exact he [z] (by simp)

namespace StreamWord
variable (hw : StreamWord z n d R w)
include hw

omit [Fintype α] in
theorem long : n < w.length := by
  have q : w.count z ≤ w.length := List.count_le_length
  rw [hw.refs] at q
  exact q

omit [Fintype α] in
theorem initial (u v : List α) (e : w = u ++ v) (h : u.length ≤ n) (j : Other z) :
    R j (u.count z - 1) ≤ u.count j.val ∧ u.count j.val ≤ R j (u.count z) := by
  constructor
  · by_cases he : u.count z = 0
    · simp [he,hw.start]
    obtain ⟨s,t,hu,hs⟩ := split_at (show u.count z - 1 < u.count z by omega)
    rw [← hs,← hw.track j s (t ++ v) (by rw [e,hu,List.append_assoc]; rfl),hu,
        List.count_append]
    omega
  · have he : 0 < v.count z := by
      have g := hw.refs
      rw [e,List.count_append] at g
      have : u.count z ≤ u.length := List.count_le_length
      omega
    obtain ⟨s,t,hv,hs⟩ := split_at he
    have f := hw.track j (u ++ s) t (by rw [e,hv,List.append_assoc])
    rw [List.count_append,List.count_append,hs,Nat.add_zero] at f
    omega

omit [Fintype α] in
theorem many {u l v : List α} (e : w = (u ++ l) ++ v)
    (h : (u ++ l).length ≤ n) (j : Other z) :
    l.count j.val ≤ 3*(l.count z + 1) := by
  have g := (hw.initial (u ++ l) v e h j).2
  have f := (hw.initial u (l ++ v) (by rw [e,List.append_assoc])
    (by simp only [List.length_append] at h; omega) j).1
  have hz : (u ++ l).count z ≤ n := List.count_le_length.trans h
  rw [List.count_append,List.count_append] at g
  rw [List.count_append] at hz
  have t := hw.slope j (u.count z - 1) _ (by omega) hz
  omega

theorem markers {u l v : List α} {k : ℕ} (e : w = (u ++ l) ++ v)
    (h : (u ++ l).length ≤ n)
    (b : k * (1 + 3 * Fintype.card (Other z)) ≤ l.length) :
    k ≤ l.count z := by
  have ht : ∑ j : Other z, l.count j.val ≤ ∑ _ : Other z, 3 * (l.count z + 1) :=
    sum_le_sum fun j _ => hw.many e h j
  simp only [sum_const,card_univ,smul_eq_mul] at ht
  rw [← count_length z l] at b
  by_contra! hh
  have hg := Nat.mul_le_mul_right (1 + 3 * Fintype.card (Other z))
    (show l.count z + 1 ≤ k from hh)
  nlinarith only [ht,b,hg]

end StreamWord
end BinomialRows.Stream

#print axioms BinomialRows.Stream.StreamWord
#print axioms BinomialRows.Stream.make_stream
#print axioms BinomialRows.Stream.StreamWord.long
#print axioms BinomialRows.Stream.StreamWord.initial
#print axioms BinomialRows.Stream.StreamWord.many
#print axioms BinomialRows.Stream.StreamWord.markers
