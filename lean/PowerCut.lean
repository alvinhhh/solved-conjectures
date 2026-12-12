import Mathlib.Data.Finset.Card

/-! Finite cuts and periodic directed traces. -/
namespace RationalPower
open Finset
variable {V E : Type*} {S T : E → V} {v : Finset V} {e : Finset E}

def Cut (S T : E → V) (v : Finset V) (e : Finset E) : Prop :=
  ∀ U : Set V, (∃ a ∈ v, a ∈ U) → (∃ b ∈ v, b ∉ U) →
    ∃ h ∈ e, ¬ (S h ∈ U ↔ T h ∈ U)

def Ends (S T : E → V) (v : Finset V) (e : Finset E) : Prop :=
  ∀ h ∈ e, S h ∈ v ∧ T h ∈ v

structure Trace (S T : E → V) (e : Finset E) (z : ℕ → E) (p : ℕ) : Prop where
  pos : 0 < p
  per : ∀ i, z (i+p) = z i
  mem : ∀ i, z i ∈ e
  next : ∀ i, T (z i) = S (z (i+1))

/-- A trace cannot cross a cut in just one direction, even if it repeats an edge. -/
theorem cut_erase [DecidableEq E] {z : ℕ → E} {p : ℕ}
    (hc : Cut S T v e) (ht : Trace S T e z p) (i : ℕ) :
    Cut S T v (e.erase (z i)) := by
  intro U ha hb
  by_contra bad
  have same (j : ℕ) (hne : z j ≠ z i) : S (z j) ∈ U ↔ T (z j) ∈ U := by
    by_contra hn
    exact bad ⟨z j, mem_erase.mpr ⟨hne, ht.mem j⟩, hn⟩
  obtain ⟨a, he, cross⟩ := hc U ha hb
  have hai : a = z i := by
    by_contra hn
    exact bad ⟨a, mem_erase.mpr ⟨hn, he⟩, cross⟩
  subst a
  have stay (n : ℕ) : S (z (i+1+n)) ∈ U ↔ T (z i) ∈ U := by
    induction n with
    | zero => rw [Nat.add_zero, ht.next]
    | succ n ih =>
      change S (z (i+1+n+1)) ∈ U ↔ T (z i) ∈ U
      rw [← ht.next (i+1+n)]
      by_cases h : z (i+1+n) = z i
      · rw [h]
      · exact (same _ h).symm.trans ih
  have ret := stay (p-1)
  rw [show i+1+(p-1) = i+p by have := ht.pos; omega, ht.per] at ret
  exact cross ret

/-- Adjoin a crossing edge together with the one new endpoint it reaches. -/
private theorem grow_steps (hc : Cut S T v e) (he : Ends S T v e) (n : ℕ)
    {B : Finset V} {D : Finset E} (hb : B.Nonempty) (hbv : B ⊆ v)
    (hde : D ⊆ e) (hd : Ends S T B D) (hn : v.card ≤ B.card + n) :
    v.card + D.card ≤ e.card + B.card := by
  classical
  induction n generalizing B D with
  | zero =>
    have := card_le_card hde
    omega
  | succ n ih =>
    by_cases hvb : v ⊆ B
    · have := card_le_card hvb
      have := card_le_card hde
      omega
    obtain ⟨a, ha⟩ := hb
    obtain ⟨b, hb, hnb⟩ := Finset.not_subset.mp hvb
    obtain ⟨f, hfe, hcross⟩ := hc (B : Set V) ⟨a, hbv ha, ha⟩ ⟨b, hb, hnb⟩
    change ¬ (S f ∈ B ↔ T f ∈ B) at hcross
    have hfd : f ∉ D := by
      intro hf
      exact hcross ⟨fun _ => (hd f hf).2, fun _ => (hd f hf).1⟩
    have out : ∃ x ∈ v, x ∉ B ∧ S f ∈ insert x B ∧ T f ∈ insert x B := by
      by_cases hs : S f ∈ B
      · exact ⟨T f, (he f hfe).2, fun ht => hcross ⟨fun _ => ht, fun _ => hs⟩,
          mem_insert.mpr (Or.inr hs), mem_insert_self ..⟩
      · have ht : T f ∈ B := by
          by_contra hn'
          exact hcross ⟨fun h => (hs h).elim, fun h => (hn' h).elim⟩
        exact ⟨S f, (he f hfe).1, hs, mem_insert_self .., mem_insert.mpr (Or.inr ht)⟩
    obtain ⟨x, hx, hxb, hsf, htf⟩ := out
    have ends : Ends S T (insert x B) (insert f D) := by
      intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact ⟨hsf, htf⟩
      · exact ⟨mem_insert.mpr (Or.inr (hd g h).1), mem_insert.mpr (Or.inr (hd g h).2)⟩
    have step := ih (B := insert x B) (D := insert f D)
      ⟨x, mem_insert_self ..⟩ (insert_subset hx hbv) (insert_subset hfe hde) ends
      (by rw [card_insert_of_notMem hxb]; omega)
    rw [card_insert_of_notMem hxb, card_insert_of_notMem hfd] at step
    omega

theorem grow_bound (hc : Cut S T v e) (he : Ends S T v e)
    {B : Finset V} {D : Finset E} (hb : B.Nonempty) (hbv : B ⊆ v)
    (hde : D ⊆ e) (hd : Ends S T B D) :
    v.card + D.card ≤ e.card + B.card :=
  grow_steps hc he v.card hb hbv hde hd (Nat.le_add_left _ _)

theorem cut_card (hc : Cut S T v e) (he : Ends S T v e) (hv : v.Nonempty) :
    v.card ≤ e.card + 1 := by
  classical
  obtain ⟨a, ha⟩ := hv
  have h := grow_bound hc he (B := {a}) (D := ∅) (singleton_nonempty _)
    (singleton_subset_iff.mpr ha) (empty_subset _) (by intro f hf; simp at hf)
  simpa only [card_empty, Nat.add_zero, card_singleton] using h

end RationalPower
