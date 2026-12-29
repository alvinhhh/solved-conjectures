import LaminarPart

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

variable {B C I : Type} [Fintype B] [DecidableEq C]

theorem Part.combine {A : B → Finset C} {p q : B → ℕ} {k n l m : ℕ} {D E : Finset C}
    (h : Part A p k n D) (g : Part A q l m E) (hd : Disjoint D E) (hb : n * l = m * k) :
    Split A (p + q) (k + l) (n + m) (D ∪ E) := by
  have disj := hd.mono h.inside g.inside
  obtain ⟨c, hc⟩ := h.used
  obtain ⟨b, hp, hbc⟩ := active_at.mp hc
  have left : 0 < (p + q) b := by rw [Pi.add_apply]; omega
  refine ⟨⟨?_, ?_, ?_, ⟨c, active_at.mpr ⟨b, left, hbc⟩⟩⟩, ?_⟩
  · obtain ⟨W, hw⟩ := h.feasible
    obtain ⟨Z, hz⟩ := g.feasible
    exact ⟨W ∪ Z, hw.join hz disj (by rw [h.voters, g.voters, hb])⟩
  · rw [← h.voters, ← g.voters]
    simp only [pop, Pi.add_apply, sum_add_distrib]
  · intro d hd'
    obtain ⟨a, ha, had⟩ := active_at.mp hd'
    rw [Pi.add_apply] at ha
    by_cases hpa : 0 < p a
    · exact mem_union_left _ (h.inside (active_at.mpr ⟨a, hpa, had⟩))
    · exact mem_union_right _ (g.inside (active_at.mpr ⟨a, by omega, had⟩))
  · rintro ⟨U, hu⟩
    obtain ⟨d, hd'⟩ := g.used
    obtain ⟨a, hq, _⟩ := active_at.mp hd'
    have right : 0 < (p + q) a := by rw [Pi.add_apply]; omega
    apply disjoint_left.mp disj hc
    exact active_at.mpr ⟨a, hq, (hu b left).trans (hu a right).symm ▸ hbc⟩

variable [DecidableEq B]

theorem unitPart {A : B → Finset C} (b : B) {D : Finset C} {k n : ℕ}
    (ha : A b = D) (hk : 0 < k) (hn : 0 < n) (hc : k ≤ D.card) :
    Part A (unitRow b n) k n D := by
  have voters : pop (unitRow b n) = n := by simp [pop, unitRow]
  have row : ∀ a, 0 < unitRow b n a → A a = D := by
    intro a h
    by_cases hab : a = b
    · exact hab ▸ ha
    · simp [unitRow, hab] at h
  obtain ⟨W, hw, hcard⟩ := exists_subset_card_eq hc
  refine ⟨⟨W, .leaf (voters.symm ▸ hn) hk row hw hcard⟩, voters, ?_, ?_⟩
  · intro c h
    obtain ⟨a, hp, hca⟩ := active_at.mp h
    exact row a hp ▸ hca
  · obtain ⟨c, hcd⟩ := card_pos.mp (hk.trans_le hc)
    exact ⟨c, active_at.mpr ⟨b, by simpa [unitRow] using hn, ha.symm ▸ hcd⟩⟩

private theorem manyAux {A : B → Finset C} (T : Finset I) (v : I → B) (u : I → C)
    {n : ℕ} (hn : 0 < n) (ht : 0 < T.card) (hi : Function.Injective u)
    (ha : ∀ i ∈ T, A (v i) = {u i}) :
    Part A (rowsOf T v n) T.card (T.card * n) (T.image u) ∧
    (1 < T.card → Split A (rowsOf T v n) T.card (T.card * n) (T.image u)) := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | @insert i S his ih =>
    have one := unitPart (v i) (ha i (mem_insert_self i S)) (k := 1) (by decide) hn (by simp)
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa [rowsOf] using one
    have rest := (ih (card_pos.mpr hs) (fun j hj => ha j (mem_insert_of_mem hj))).1
    have hd : Disjoint ({u i} : Finset C) (S.image u) := by
      rw [disjoint_singleton_left]
      intro h
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      exact his (hi he ▸ hj)
    have split := one.combine rest hd (by rw [Nat.mul_one, Nat.mul_comm n])
    rw [card_insert_of_notMem his, Nat.add_comm S.card, Nat.add_mul, Nat.one_mul, image_insert]
    have rows : rowsOf (insert i S) v n = unitRow (v i) n + rowsOf S v n :=
      by rw [rowsOf, sum_insert his, rowsOf]
    rw [rows, Finset.insert_eq]
    exact ⟨split.toPart, fun _ => split⟩

theorem manyPart {A : B → Finset C} (T : Finset I) (v : I → B) (u : I → C)
    {n : ℕ} (hn : 0 < n) (ht : 0 < T.card) (hi : Function.Injective u)
    (ha : ∀ i ∈ T, A (v i) = {u i}) :
    Part A (rowsOf T v n) T.card (T.card * n) (T.image u) :=
  (manyAux T v u hn ht hi ha).1

theorem manySplit {A : B → Finset C} (T : Finset I) (v : I → B) (u : I → C)
    {n : ℕ} (hn : 0 < n) (ht : 1 < T.card) (hi : Function.Injective u)
    (ha : ∀ i ∈ T, A (v i) = {u i}) :
    Split A (rowsOf T v n) T.card (T.card * n) (T.image u) :=
  (manyAux T v u hn (by omega) hi ha).2 ht


end LaminarConsistency
end
