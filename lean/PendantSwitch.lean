import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Rotate

/-! Switching representatives of consecutive intersections of labelled finite sets. -/

namespace PendantSwitch

open Finset
variable {ι α : Type*}

section Counting
variable [DecidableEq α]

/-- The touched indices are counted with multiplicity one per touched representative.
Take the extra row F empty for a cycle, or equal to the last row for path extension. -/
theorem switch_bound {I : Finset ι} {X : ι → Finset α} {D Y z F : Finset α} {a : ℕ}
    (hI : I.card = (Y ∩ z).card) (hY : Y ⊆ D) (hz : z ⊆ D) (hF : F ⊆ D)
    (hX : ∀ i ∈ I, X i ⊆ D ∧ a ≤ (X i).card)
    (hp : (I : Set ι).PairwiseDisjoint (fun i => X i \ Y))
    (hf : Disjoint (z \ Y) (F \ Y))
    (hs : ∀ i ∈ I, Disjoint ((z \ Y) ∪ (F \ Y)) (X i \ Y)) :
    z.card - I.card + (F \ Y).card + I.card * (a - Y.card) ≤ D.card - Y.card := by
  let R := fun i => X i \ Y
  have hu : ((z \ Y) ∪ (F \ Y)) ∪ I.biUnion R ⊆ D \ Y :=
    union_subset (union_subset (sdiff_subset_sdiff_left Y hz) (sdiff_subset_sdiff_left Y hF))
      (biUnion_subset.mpr fun i hi => sdiff_subset_sdiff_left Y (hX i hi).1)
  have hc := card_le_card hu
  rw [card_union_of_disjoint ((disjoint_biUnion_right _ _ _).mpr hs),
    card_union_of_disjoint hf, card_biUnion hp, card_sdiff_of_subset hY,
    card_sdiff, ← hI] at hc
  refine le_trans (Nat.add_le_add_left ?_ _) hc
  rw [← Nat.nsmul_eq_mul]
  exact I.card_nsmul_le_sum _ _ fun i hi =>
    (Nat.sub_le_sub_right (hX i hi).2 _).trans (le_card_sdiff Y (X i))

/-- When there is a touch, either the new row and a touched predecessor share
a free point, or two different touched predecessors share a free point. -/
theorem common_switch {I : Finset ι} {X : ι → Finset α} {D Y z : Finset α} {a : ℕ}
    (hI : I.card = (Y ∩ z).card) (ht : I.Nonempty) (hY : Y ⊆ D) (hz : z ⊆ D)
    (hX : ∀ i ∈ I, X i ⊆ D ∧ a ≤ (X i).card)
    (hp : Y.card < a) (hd : D.card + 1 < z.card + a) :
    (∃ i ∈ I, ∃ w ∈ X i \ Y, w ∈ z) ∨
    (∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ∃ w ∈ X i \ Y, w ∈ X j) := by
  by_contra h
  have hpair : (I : Set ι).PairwiseDisjoint (fun i => X i \ Y) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun w hw hw' => h (.inr ⟨i, hi, j, hj, hij, w, hw,
      (mem_sdiff.mp hw').1⟩)
  have hs : ∀ i ∈ I, Disjoint (z \ Y) (X i \ Y) :=
    fun i hi => disjoint_left.mpr fun w hw hw' => h (.inl ⟨i, hi, w, hw', (mem_sdiff.mp hw).1⟩)
  have hb := switch_bound hI hY hz (empty_subset D) hX hpair (by simp) (by simpa using hs)
  obtain ⟨t, he⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ht).ne'
  rw [he, Nat.succ_mul] at hb
  have := Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt hp)
  omega

/-- An untouched new row can split a link using two distinct unused points. -/
theorem split_link {D Y z A B : Finset α} (hz : z ⊆ D) (ha : A ⊆ D) (hb : B ⊆ D)
    (ht : Disjoint Y z) (hA : D.card < A.card + z.card)
    (hB : D.card + 1 < B.card + z.card) :
    ∃ u ∈ A \ Y, ∃ v ∈ B \ Y, u ∈ z ∧ v ∈ z ∧ u ≠ v := by
  have ha' := card_le_card (union_subset ha hz)
  have hb' := card_le_card (union_subset hb hz)
  have := card_inter_add_card_union A z
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (A ∩ z).card by omega)
  have := card_inter_add_card_union B z
  obtain ⟨v, hv, hne⟩ := exists_mem_ne (show 1 < (B ∩ z).card by omega) u
  obtain ⟨hua, huz⟩ := mem_inter.mp hu
  obtain ⟨hvb, hvz⟩ := mem_inter.mp hv
  exact ⟨u, mem_sdiff.mpr ⟨hua, disjoint_left.mp ht.symm huz⟩,
    v, mem_sdiff.mpr ⟨hvb, disjoint_left.mp ht.symm hvz⟩, huz, hvz, hne.symm⟩

/-- For path extension the last row contributes one more unused part.
In particular separation is impossible if the ground set has fewer than a + |z| points. -/
theorem extension_bound {I : Finset ι} {X : ι → Finset α} {D Y z F : Finset α} {a : ℕ}
    (hI : I.card = (Y ∩ z).card) (hY : Y ⊆ D) (hz : z ⊆ D) (hF : F ⊆ D)
    (hX : ∀ i ∈ I, X i ⊆ D ∧ a ≤ (X i).card)
    (hp : (I : Set ι).PairwiseDisjoint (fun i => X i \ Y))
    (hf : Disjoint (z \ Y) (F \ Y))
    (hs : ∀ i ∈ I, Disjoint ((z \ Y) ∪ (F \ Y)) (X i \ Y))
    (hl : a ≤ F.card) (hy : Y.card < a) :
    z.card + a + I.card * (a - Y.card - 1) ≤ D.card := by
  have hb := switch_bound hI hY hz hF hX hp hf hs
  have h₁ := le_card_sdiff Y F
  have h₂ := card_le_card hY
  have he : a - Y.card = (a - Y.card - 1).succ := by omega
  rw [he, Nat.mul_succ] at hb
  omega

end Counting

/- Each step records its departing row and its representative. Multisets
track exactly what is used, independently of the order of traversal. -/
private inductive Walk (X : ι → Finset α) : ι → ι → Multiset (ι × α) → Prop
  | nil (i) : Walk X i i 0
  | step {i j k y M} (hi : y ∈ X i) (hj : y ∈ X j) (p : Walk X j k M) :
      Walk X i k ((i,y) ::ₘ M)

section Walk
variable {X : ι → Finset α} {i j k : ι} {M N : Multiset (ι × α)}

private theorem Walk.append (p : Walk X i j M) (q : Walk X j k N) : Walk X i k (M + N) := by
  induction p with
  | nil => rwa [zero_add]
  | step hi hj _ ih => rw [Multiset.cons_add]; exact .step hi hj (ih q)

private theorem Walk.reverse (p : Walk X i j M) :
    ∃ N, Walk X j i N ∧ i ::ₘ N.map Prod.fst = j ::ₘ M.map Prod.fst ∧
      N.map Prod.snd = M.map Prod.snd := by
  induction p with
  | nil => exact ⟨0, .nil _, rfl, rfl⟩
  | @step i j k y M hi hj _ ih =>
    obtain ⟨N, q, hr, hy⟩ := ih
    refine ⟨_, q.append (.step hj hi (.nil _)), ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.add_cons, add_zero]
      rw [hr, Multiset.cons_swap]
    · simp only [Multiset.map_cons, Multiset.add_cons, add_zero, hy]

private theorem Walk.cut {a b : ι} {y : α} (p : Walk X a b M) (he : (i,y) ∈ M) :
    ∃ j P Q, Walk X a i P ∧ y ∈ X i ∧ y ∈ X j ∧ Walk X j b Q ∧
      M = (i,y) ::ₘ (P + Q) := by
  induction p with
  | nil => simp at he
  | @step a b c w M ha hb p ih =>
    rcases Multiset.mem_cons.mp he with he | he
    · cases he
      exact ⟨b, 0, M, .nil _, ha, hb, p, by rw [zero_add]⟩
    · obtain ⟨j, P, Q, l, hi, hj, r, hM⟩ := ih he
      exact ⟨j, (a,w) ::ₘ P, Q, .step ha hb l, hi, hj, r,
        by rw [hM, Multiset.cons_add, Multiset.cons_swap]⟩

private theorem Walk.openAt {y : α} (p : Walk X k k M) (he : (i,y) ∈ M) :
    ∃ j P, y ∈ X i ∧ y ∈ X j ∧ Walk X j i P ∧ M = (i,y) ::ₘ P := by
  obtain ⟨j, P, Q, l, hi, hj, r, hM⟩ := p.cut he
  exact ⟨j, Q + P, hi, hj, r.append l, by rw [hM, add_comm]⟩

private theorem Walk.lists (p : Walk X i j M) :
    ∃ (r s : List ι) (u : List α), r ++ [j] = i :: s ∧
      (r : Multiset ι) = M.map Prod.fst ∧ (u : Multiset α) = M.map Prod.snd ∧
      List.Forall₂ (fun x y => y ∈ X x) r u ∧ List.Forall₂ (fun x y => y ∈ X x) s u := by
  induction p with
  | nil => exact ⟨[], [], [], rfl, rfl, rfl, .nil, .nil⟩
  | @step i j k y M hi hj _ ih =>
    obtain ⟨r, s, u, h, hr, hu, h₁, h₂⟩ := ih
    exact ⟨i :: r, j :: s, y :: u, by simp [h], by rw [← Multiset.cons_coe, hr, Multiset.map_cons],
      by rw [← Multiset.cons_coe, hu, Multiset.map_cons],
      .cons hi h₁, .cons hj h₂⟩

end Walk

private def Circuit (X : ι → Finset α) (S : Multiset ι) : Prop :=
  ∃ k M, Walk X k k M ∧ M.map Prod.fst = S ∧ (M.map Prod.snd).Nodup

private theorem grow {X : ι → Finset α} {z : ι} {S : Finset ι} {D : Finset α} {a : ℕ}
    (hd : D.card + 1 < a + a) (hs : S.Nonempty) (hp : S.card < a)
    (hx : ∀ i ∈ S, X i ⊆ D ∧ a ≤ (X i).card)
    (hz : X z ⊆ D ∧ a ≤ (X z).card) (c : Circuit X S.val) :
    Circuit X (z ::ₘ S.val) := by
  classical
  obtain ⟨k, M, p, hr, hn⟩ := c
  let E : Finset (ι × α) := ⟨M, Multiset.Nodup.of_map _ hn⟩
  let Y : Finset α := ⟨M.map Prod.snd, hn⟩
  let I := E.filter fun e => e.2 ∈ X z
  have hy : Set.InjOn Prod.snd (E : Set (ι × α)) :=
    fun e he f hf => Multiset.inj_on_of_nodup_map hn e he f hf
  have hI : I.card = (Y ∩ X z).card := by
    have he : E.image Prod.snd = Y := eq_of_veq (image_val_of_injOn hy)
    have ht : Set.InjOn Prod.snd (I : Set (ι × α)) := hy.mono (filter_subset _ E)
    rw [← he, ← filter_mem_eq_inter, filter_image, card_image_of_injOn ht]
  have hrow : ∀ e ∈ E, X e.1 ⊆ D ∧ a ≤ (X e.1).card := by
    intro e he
    apply hx
    change e.1 ∈ S.val
    rw [← hr]
    exact Multiset.mem_map_of_mem _ he
  have hY : Y ⊆ D := by
    intro y hy'
    obtain ⟨⟨i, w⟩, he, rfl⟩ := Multiset.mem_map.mp (show y ∈ M.map Prod.snd from hy')
    obtain ⟨_, _, hi, _⟩ := p.openAt he
    exact (hrow (i, w) he).1 hi
  have hcard : Y.card = S.card := by
    change (M.map Prod.snd).card = S.val.card
    rw [← hr, Multiset.card_map, Multiset.card_map]
  have hsize : D.card + 1 < (X z).card + a := by have := hz.2; omega
  -- Splitting one link can retain its old point or replace it by a second free point.
  have bridge : ∀ {i j y P u v}, M = (i, y) ::ₘ P → Walk X j i P →
      u ∈ X i \ Y → u ∈ X z → v ∈ X z → v ∈ X j → u ≠ v →
      (v = y ∨ v ∉ Y) → Circuit X (z ::ₘ S.val) := by
    intro i j y P u v hm q hui huz hvz hvj huv hv
    obtain ⟨hui', hu⟩ := mem_sdiff.mp hui
    change u ∉ M.map Prod.snd at hu
    change v = y ∨ v ∉ M.map Prod.snd at hv
    rw [hm, Multiset.map_cons] at hn hu hv
    have hv' : v ∉ P.map Prod.snd := by
      rcases hv with rfl | hv
      · exact (Multiset.nodup_cons.mp hn).1
      · exact fun h => hv (Multiset.mem_cons_of_mem h)
    refine ⟨_, _, .step hui' huz (.step hvz hvj q), ?_, ?_⟩
    · rw [← hr, hm, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.cons_swap]
    · rw [Multiset.map_cons, Multiset.map_cons, Multiset.nodup_cons, Multiset.nodup_cons]
      exact ⟨fun h => (Multiset.mem_cons.mp h).elim huv (fun h' => hu
        (Multiset.mem_cons_of_mem h')), hv', (Multiset.nodup_cons.mp hn).2⟩
  by_cases ht : I.Nonempty
  · have hi : ∀ e ∈ I, X e.1 ⊆ D ∧ a ≤ (X e.1).card :=
      fun e he => hrow e (mem_filter.mp he).1
    rcases common_switch (X := fun e => X e.1) hI ht hY hz.1 hi (by omega) hsize with
      ⟨⟨i, y⟩, he, w, hwi, hwz⟩ | ⟨⟨i, y⟩, he, ⟨j, x⟩, hf, hne, w, hwi, hwj⟩
    · obtain ⟨he, hyz⟩ := mem_filter.mp he
      obtain ⟨j, P, _, hyj, q, hm⟩ := p.openAt he
      have hyy : y ∈ Y := Multiset.mem_map_of_mem Prod.snd (show (i, y) ∈ M from he)
      exact bridge hm q hwi hwz hyz hyj (fun e => (mem_sdiff.mp hwi).2 (e ▸ hyy)) (.inl rfl)
    · obtain ⟨he, hyz⟩ := mem_filter.mp he
      obtain ⟨hf, hxz⟩ := mem_filter.mp hf
      obtain ⟨u, P, _, hyu, q, hm⟩ := p.openAt he
      have hf' : (j, x) ∈ P := by
        change (j, x) ∈ M at hf
        rw [hm] at hf
        exact (Multiset.mem_cons.mp hf).resolve_left hne.symm
      obtain ⟨v, Q, R, l, _, hxv, r, hP⟩ := q.cut hf'
      obtain ⟨T, t, htr, hty⟩ := l.reverse
      obtain ⟨hwi', hw⟩ := mem_sdiff.mp hwi
      -- i to j, backwards to u, then through z to v and on to i.
      refine ⟨i, _, .step hwi' hwj (t.append (.step hyu hyz (.step hxz hxv r))), ?_, ?_⟩
      · rw [← hr, hm, hP]
        simp only [Multiset.map_add, Multiset.map_cons, Multiset.add_cons]
        rw [Multiset.cons_swap u z, ← Multiset.cons_add, htr, Multiset.cons_add,
          Multiset.cons_swap i z]
      · have hn' := Multiset.nodup_cons.mpr (show w ∉ M.map Prod.snd ∧
            (M.map Prod.snd).Nodup from ⟨hw, hn⟩)
        rw [hm, hP] at hn'
        simpa only [Multiset.map_add, Multiset.map_cons, Multiset.add_cons, hty] using hn'
  · have hdis : Disjoint Y (X z) := by
      rw [disjoint_iff_inter_eq_empty, ← card_eq_zero, ← hI]
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)
    obtain ⟨i, hi⟩ := hs
    change i ∈ S.val at hi
    rw [← hr] at hi
    obtain ⟨⟨i, y⟩, he, _⟩ := Multiset.mem_map.mp hi
    obtain ⟨j, P, _, _, q, hm⟩ := p.openAt he
    have hj : j ∈ S := by
      change j ∈ S.val
      rw [← hr, hm, Multiset.map_cons]
      cases q with
      | nil => exact Multiset.mem_cons_self _ _
      | step =>
        rw [Multiset.map_cons]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    obtain ⟨hai, hbi⟩ := hrow (i, y) he
    obtain ⟨haj, hbj⟩ := hx j hj
    obtain ⟨u, hui, v, hvj, huz, hvz, huv⟩ :=
      split_link hz.1 hai haj hdis (by omega) (by omega)
    exact bridge hm q hui huz hvz (mem_sdiff.mp hvj).1 huv (.inr (mem_sdiff.mp hvj).2)

private theorem strict_circuit {X : ι → Finset α} {S : Finset ι} {D : Finset α} {a : ℕ}
    (hd : D.card + 1 < a + a) (hs : S.Nonempty) (hp : S.card ≤ a)
    (hx : ∀ i ∈ S, X i ⊆ D ∧ a ≤ (X i).card) : Circuit X S.val := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton z =>
    have := (hx z (mem_singleton_self _)).2
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (X z).card by omega)
    exact ⟨z, _, .step hy hy (.nil z), rfl, by simp⟩
  | cons z S hz hs ih =>
    rw [card_cons] at hp
    have hx' : ∀ i ∈ S, X i ⊆ D ∧ a ≤ (X i).card :=
      fun i hi => hx i (mem_cons_of_mem hi)
    exact grow hd hs hp hx' (hx z (mem_cons_self _ _)) (ih (by omega) hx')

/-- Strict cycle lemma. The row order lists each label exactly once. The distinct
points are incident both with these rows and with their cyclic successors. -/
theorem strict_cycle {X : ι → Finset α} {S : Finset ι} {D : Finset α} {a : ℕ}
    (hd : D.card + 1 < a + a) (hs : 2 ≤ S.card) (hp : S.card ≤ a)
    (hx : ∀ i ∈ S, X i ⊆ D ∧ a ≤ (X i).card) :
    ∃ (rows : List ι) (points : List α), (rows : Multiset ι) = S.val ∧ points.Nodup ∧
      List.Forall₂ (fun i y => y ∈ X i) rows points ∧
      List.Forall₂ (fun i y => y ∈ X i) (rows.rotate 1) points := by
  obtain ⟨k, M, p, hm, hn⟩ := strict_circuit hd (card_pos.mp (by omega)) hp hx
  obtain ⟨r, s, u, h, hr, hu, h₁, h₂⟩ := p.lists
  have hrot : r.rotate 1 = s := by
    cases r with
    | nil => simpa using (List.cons.inj h).2
    | cons i t =>
      obtain ⟨hi, ht⟩ := List.cons.inj h
      rw [List.rotate_cons_succ, List.rotate_zero, hi]
      exact ht
  exact ⟨r, u, hr.trans hm, Multiset.coe_nodup.mp (hu.symm ▸ hn), h₁, hrot.symm ▸ h₂⟩

#print axioms switch_bound
#print axioms common_switch
#print axioms split_link
#print axioms extension_bound
#print axioms strict_cycle

end PendantSwitch
