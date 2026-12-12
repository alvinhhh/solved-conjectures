import TraceDistinct
import Mathlib.Data.Nat.Find

namespace RationalPower.Circuits

variable {α : Type*} [LinearOrder α]

private def earlier (X : ℕ → α) (p a b : ℕ) : Prop :=
  ∃ m < p, (∀ t < m, X (a + t) = X (b + t)) ∧ X (a + m) < X (b + m)

private lemma earlier_irrefl (X : ℕ → α) (p a : ℕ) : ¬ earlier X p a a := by
  rintro ⟨m, _, _, h⟩
  exact (lt_irrefl _) h

private lemma earlier_trans {X : ℕ → α} {p a b c : ℕ}
    (hab : earlier X p a b) (hbc : earlier X p b c) : earlier X p a c := by
  obtain ⟨i, hi, he, hlt⟩ := hab
  obtain ⟨j, hj, hf, hgt⟩ := hbc
  rcases lt_trichotomy i j with h | h | h
  · refine ⟨i, hi, fun t ht => (he t ht).trans (hf t (ht.trans h)), ?_⟩
    rw [← hf i h]
    exact hlt
  · subst j
    exact ⟨i, hi, fun t ht => (he t ht).trans (hf t ht), hlt.trans hgt⟩
  · refine ⟨j, hj, fun t ht => (he t (ht.trans h)).trans (hf t ht), ?_⟩
    rw [he j h]
    exact hgt

private lemma least_start (X : ℕ → α) (p n : ℕ) :
    ∃ a ≤ n, ∀ b ≤ n, ¬ earlier X p b a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro b hb
    rw [show b = 0 by omega]
    exact earlier_irrefl _ _ _
  | succ n ih =>
    obtain ⟨a, ha, hmin⟩ := ih
    by_cases h : earlier X p (n + 1) a
    · refine ⟨n + 1, le_rfl, ?_⟩
      intro b hb hba
      by_cases he : b = n + 1
      · subst b
        exact earlier_irrefl _ _ _ hba
      · exact hmin b (by omega) (earlier_trans hba h)
    · refine ⟨a, by omega, ?_⟩
      intro b hb
      by_cases he : b = n + 1
      · subst b
        exact h
      · exact hmin b (by omega)

private lemma earlier_of_ne {X : ℕ → α} {p a b : ℕ}
    (hne : block X a p ≠ block X b p) (hmin : ¬ earlier X p b a) :
    earlier X p a b := by
  classical
  have hex : ∃ m, m < p ∧ X (a + m) ≠ X (b + m) := by
    by_contra h
    apply hne
    apply (block_agree X X a b p).mpr
    intro m hm
    by_contra he
    exact h ⟨m, hm, he⟩
  obtain ⟨hm, hdiff⟩ := Nat.find_spec hex
  have hsame : ∀ t < Nat.find hex, X (a + t) = X (b + t) := by
    intro t ht
    by_contra he
    exact Nat.find_min hex ht ⟨ht.trans hm, he⟩
  rcases lt_trichotomy (X (a + Nat.find hex)) (X (b + Nat.find hex)) with h | h | h
  · exact ⟨_, hm, hsame, h⟩
  · exact (hdiff h).elim
  · exact (hmin ⟨_, hm, fun t ht => (hsame t ht).symm, h⟩).elim

theorem rotate_first (X : ℕ → α) (p : ℕ) (hp : 0 < p)
    (hx : ∀ i, X (i + p) = X i)
    (hd : ∀ a b : ℕ, a < p → b < p → a ≠ b → block X a p ≠ block X b p) :
    ∃ s < p, First (fun i => X (s + i)) p := by
  obtain ⟨s, hs, hmin⟩ := least_start X p (p - 1)
  have hsp : s < p := by omega
  refine ⟨s, hsp, ?_⟩
  intro q hq hqp
  obtain ⟨b, hb, hne, hshift⟩ :
      ∃ b < p, s ≠ b ∧ ∀ i, X (b + i) = X (s + (q + i)) := by
    by_cases h : s + q < p
    · exact ⟨s + q, h, by omega, fun i => by rw [Nat.add_assoc]⟩
    · refine ⟨s + q - p, by omega, by omega, ?_⟩
      intro i
      rw [show s + (q + i) = (s + q - p + i) + p by omega, hx]
  obtain ⟨m, hm, he, hlt⟩ := earlier_of_ne (hd s b hsp hb hne) (hmin b (by omega))
  exact ⟨m, hm, fun t ht => (he t ht).trans (hshift t), hlt.trans_eq (hshift m)⟩

end RationalPower.Circuits
