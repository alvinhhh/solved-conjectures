import SixGallaiCut
import SixGallaiSmall
import SixGallaiFive

/-! Upper-bound induction for an arbitrary set of allowed triangle colours.
The external graph inputs are `Splits`, `Replacement` and `SideCost`. -/
namespace SixGallai
open Finset

universe u v
variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
  {col : V → V → C} {U I A Z : Finset V} {X : V → Finset V}
  {K R S : Finset C} {r s : C}

omit [DecidableEq C] in
theorem Cut.palettes (cut : Cut col U A Z r) (sym : Symm col)
    (left : Palette col A K) (right : Palette col Z K) (hr : r ∈ K) : Palette col U K := by
  intro x hx y hy xy
  rw [← cut.2.2.2.1] at hx hy
  rcases mem_union.mp hx with hxa | hxz <;> rcases mem_union.mp hy with hya | hyz
  · exact left _ hxa _ hya xy
  · rw [cut.2.2.2.2 x hxa y hyz]; exact hr
  · rw [(cut.reverse sym).2.2.2.2 x hxz y hya]; exact hr
  · exact right _ hxz _ hyz xy

/-- Charge one of the two active-set covers to a neighbour joined in its colour. -/
theorem Partition.active_cost (p : Partition col U I X R) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (adm : Admissible col U) (pal : Palette col U K)
    (four : I.card = 4) (base : R = {r,s}) (rs : r ≠ s)
    (hn : 2 ≤ (K \ R).card) (ih : UpTo.{u,v} C (K \ R).card)
    {e i : V} (he : e ∈ I) (hi : i ∈ I) (ei : e ≠ i) (join : col e i = r)
    (pi : Palette col (X i) (K \ R)) :
    ∃ D ⊆ active col (X e) r, ¬ Edge col (active col (X e) r \ D) r ∧
      D.card + (X i).card ≤ Q (K \ R).card + B ((K \ R).card / 2) := by
  have subI := p.block_subset hi
  have subE := p.block_subset he
  have hr : r ∈ R := by simp [base]
  have hs : s ∈ R := by simp [base]
  have new : r ∉ K \ R := fun h => (mem_sdiff.mp h).2 hr
  by_cases ne : (active col (X e) r).Nonempty
  · have cut := p.block_cut he hi ei active_sub ne join
    have sub : active col (X e) r ∪ X i ⊆ U :=
      union_subset (Subset.trans active_sub subE) subI
    have dis := p.separate sym g adm four he hr hs rs
    have left : Palette col (active col (X e) r) (insert r (K \ R)) := by
      intro x hx y hy xy
      have mx := active_sub hx
      have my := active_sub hy
      by_cases edge : col x y = r
      · exact mem_insert.mpr (Or.inl edge)
      refine mem_insert.mpr (Or.inr (mem_sdiff.mpr
        ⟨pal _ (subE mx) _ (subE my) xy, ?_⟩))
      intro edge'
      rw [base] at edge'
      have es := mem_singleton.mp ((mem_insert.mp edge').resolve_left edge)
      exact disjoint_left.mp dis hx (active_ends sym mx my xy es).1
    have joint := cut.palettes sym left (pi.enlarge (subset_insert _ _)) (mem_insert_self _ _)
    have no : ¬ Edge col (X i) r := by
      rintro ⟨x, hx, y, hy, xy, e⟩
      exact new (e ▸ pi x hx y hy xy)
    obtain ⟨D, d, clean, price, _⟩ :=
      cost hn ih new sym (g.restrict sub) (sp.restrict sub) (adm.restrict sub) joint cut no
    exact ⟨D, d, clean, price⟩
  · have size := ih sym (g.restrict subI) (sp.restrict subI) (adm.restrict subI) pi hn le_rfl
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · rintro ⟨x, hx, _⟩
      exact ne ⟨x, (mem_sdiff.mp hx).1⟩
    · rw [card_empty]; omega

theorem Partition.four_sharp (p : Partition col U I X R) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (adm : Admissible col U) (pal : Palette col U K)
    (hk : 3 ≤ K.card) (ih : UpTo.{u,v} C (K.card - 1)) (pos : 1 ≤ S.card)
    (v : Sees col I R) (two : R.card = 2) (four : I.card = 4) :
    U.card ≤ bound K.card S.card := by
  obtain ⟨r, s, rs, base⟩ := card_eq_two.mp two
  obtain ⟨e, he, clean⟩ := p.exceptional sym adm pal four
  obtain ⟨a, ha, ea, ca⟩ := v e he r (by simp [base])
  obtain ⟨b, hb, eb, cb⟩ := v e he s (by simp [base])
  have ab : a ≠ b := by
    rintro rfl
    exact rs (ca.symm.trans cb)
  obtain ⟨d, hd, de, da, db, order⟩ := p.last_block four he ha hb ea eb ab
  have pa := clean a ha ea.symm
  have pb := clean b hb eb.symm
  have pd := clean d hd de
  by_cases three : K.card = 3
  · rw [three]
    exact (p.four_three sym g adm pal three four v rs base he ha hb hd ea eb de.symm ab
      da.symm db.symm ca cb pa pb pd order).trans (three_bound pos)
  have n : (K \ R).card = K.card - 2 := by
    rw [card_sdiff_of_subset (p.used v pal), two]
  have hn : 2 ≤ (K \ R).card := by omega
  have less : UpTo.{u,v} C (K \ R).card := by
    intro W inst f T L hsym hg hsp hadm hpal h2 hle
    exact ih hsym hg hsp hadm hpal h2 (by omega)
  obtain ⟨D, dsub, dc, dprice⟩ :=
    p.active_cost cost sym g sp adm pal four base rs hn less he ha ea ca pa
  have swap : R = {s,r} := base.trans (pair_comm r s)
  obtain ⟨F, fsub, fc, fprice⟩ :=
    p.active_cost cost sym g sp adm pal four swap rs.symm hn less he hb eb cb pb
  have sub : D ∪ F ⊆ X e :=
    union_subset (Subset.trans dsub active_sub) (Subset.trans fsub active_sub)
  have subE := p.block_subset he
  have rest : X e \ (D ∪ F) ⊆ U := Subset.trans sdiff_subset subE
  have remPal := remove_covers sym (pal.restrict subE) base dc fc
  have remSize := less sym (g.restrict rest) (sp.restrict rest) (adm.restrict rest) remPal hn le_rfl
  rw [card_sdiff_of_subset sub] at remSize
  have subD := p.block_subset hd
  have last := less sym (g.restrict subD) (sp.restrict subD) (adm.restrict subD) pd hn le_rfl
  have both := card_union_le D F
  have total : U.card ≤ 4 * Q (K \ R).card + 2 * B ((K \ R).card / 2) := by omega
  have cap := four_cost hn
  rw [show (K \ R).card + 2 = K.card by omega] at cap
  exact total.trans (cap.le.trans (B_le_bound _ _))

/-- Sharp induction assertion over arbitrary vertex types in the same universe. -/
def Below.{a,b} (C : Type b) (n : ℕ) : Prop :=
  ∀ {V : Type a} [DecidableEq V] {col : V → V → C} {U : Finset V} {K S : Finset C},
    Symm col → Gallai col U → Splits col U → Admissible col U → Palette col U K →
    2 ≤ K.card → K.card < n → Allowed col U S → U.card ≤ bound K.card S.card

theorem sharp_induction (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C) (n : ℕ) :
    Below.{u,v} C n := by
  induction n with
  | zero =>
    intro V inst col U K S sym g sp adm pal hk lt allow
    omega
  | succ n ih =>
    intro V inst col U K S sym g sp adm pal hk lt allow
    by_cases two : K.card = 2
    · have size := adm U (Subset.refl _) K two.le pal
      rw [two]
      exact (size.trans (show 5 ≤ B 2 by decide)).trans (B_le_bound _ _)
    have large : 3 ≤ K.card := by omega
    by_cases ex : ∃ r, Triangle col U r
    · obtain ⟨r, tri⟩ := ex
      have pos : 1 ≤ S.card := card_pos.mpr ⟨r, allow r tri⟩
      have big : 2 ≤ U.card := by
        obtain ⟨x, hx, y, hy, _, _, xy, _⟩ := tri
        exact one_lt_card.mpr ⟨x,hx,y,hy,xy⟩
      have smaller : UpTo.{u,v} C (K.card - 1) := by
        intro W inst' f T L hs hg hp ha hpal h2 hle
        exact ih (S := L) hs hg hp ha hpal h2 (by omega) (fun _ h => h.used hpal)
      by_cases cuts : ∃ A Z r, Cut col U A Z r
      · obtain ⟨A,Z,c,cut⟩ := cuts
        exact cut.sharp rep cost sym g sp adm pal large smaller allow pos
      obtain ⟨I,X,R,p⟩ := sp U (Subset.refl _) big
      obtain ⟨base,v⟩ := p.both cuts
      have lo := p.four_le sym v base
      have hi := adm I p.reps R p.2.1 p.reduced
      by_cases four : I.card = 4
      · exact p.four_sharp cost sym g sp adm pal large smaller pos v base four
      have five : I.card = 5 := by omega
      have rem : (K \ R).card = K.card - 2 := by
        rw [card_sdiff_of_subset (p.used v pal), base]
      by_cases three : K.card = 3
      · rw [three]
        exact (p.five_three sym adm pal five (by omega)).trans (three_bound pos)
      apply p.five_step sym adm pal five (by omega)
      intro i hi
      have sub := p.block_subset hi
      exact ih sym (g.restrict sub) (sp.restrict sub) (adm.restrict sub)
        (p.clean sym adm pal five hi) (by omega) (by omega) (allow.local_colours sub)
    · have nt : NoMono col U := fun c t => ex ⟨c,t⟩
      exact (order_bound sym sp pal nt).trans (B_le_bound _ _)

/-- Conditional upper half of (1). The allowed set need not be minimal. -/
theorem sharp_upper (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U) (adm : Admissible col U)
    (pal : Palette col U K) (hk : 2 ≤ K.card) (allow : Allowed col U S) :
    U.card ≤ B K.card + if K.card % 2 = 0 then 0 else min S.card (K.card - 2) :=
  sharp_induction rep cost (K.card + 1) sym g sp adm pal hk (Nat.lt_succ_self _) allow

theorem unrestricted_upper (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U) (adm : Admissible col U)
    (pal : Palette col U K) (hk : 2 ≤ K.card) : U.card ≤ Q K.card :=
  sharp_upper rep cost sym g sp adm pal hk (S := K) (fun _ tri => tri.used pal)

/-- Above the stated order there is a six-set using at most two colours. -/
theorem six_clique (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (pal : Palette col U K) (hk : 2 ≤ K.card) (allow : Allowed col U S)
    (large : bound K.card S.card < U.card) :
    ∃ T ⊆ U, T.card = 6 ∧ ∃ L : Finset C, L.card ≤ 2 ∧ Palette col T L := by
  by_contra no
  have adm : Admissible col U := by
    intro W sub L small p
    by_contra h
    obtain ⟨T, ht, nt⟩ := exists_subset_card_eq (show 6 ≤ W.card by omega)
    exact no ⟨T, Subset.trans ht sub, nt, L, small, p.restrict ht⟩
  exact (Nat.not_lt.mpr (sharp_upper rep cost sym g sp adm pal hk allow)) large

/-- The even-palette Wang–Zhang threshold, conditional on the same graph inputs. -/
theorem even_six (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (pal : Palette col U K) {a : ℕ} (hk : K.card = 2 * a) (pos : 1 ≤ a)
    (large : 5 ^ a + 1 ≤ U.card) :
    ∃ T ⊆ U, T.card = 6 ∧ ∃ L : Finset C, L.card ≤ 2 ∧ Palette col T L := by
  apply six_clique rep cost sym g sp pal (by omega) (S := K) (fun _ h => h.used pal)
  rw [bound, hk, B_even]
  split <;> omega

/-- The odd-palette Wang–Zhang threshold, including three colours. -/
theorem odd_six (rep : Replacement.{u,v} C) (cost : SideCost.{u,v} C)
    (sym : Symm col) (g : Gallai col U) (sp : Splits col U)
    (pal : Palette col U K) {a : ℕ} (hk : K.card = 2 * a + 1) (pos : 1 ≤ a)
    (large : 2 * 5 ^ a + K.card - 1 ≤ U.card) :
    ∃ T ⊆ U, T.card = 6 ∧ ∃ L : Finset C, L.card ≤ 2 ∧ Palette col T L := by
  apply six_clique rep cost sym g sp pal (by omega) (S := K) (fun _ h => h.used pal)
  rw [bound, hk, B_odd]
  split <;> omega

end SixGallai

#print axioms SixGallai.Cut.palettes
#print axioms SixGallai.Partition.active_cost
#print axioms SixGallai.Partition.four_sharp
#print axioms SixGallai.Below
#print axioms SixGallai.sharp_induction
#print axioms SixGallai.sharp_upper
#print axioms SixGallai.unrestricted_upper
#print axioms SixGallai.six_clique
#print axioms SixGallai.even_six
#print axioms SixGallai.odd_six
