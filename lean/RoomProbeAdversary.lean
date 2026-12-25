import RoomProbeAnswer

/-!
# Consistent online answers for both types of probe

Keep a full ranking as a provisional completion. Only entries already used in answers,
together with the self entry in every row, are fixed. A transposition of two unfixed
names lets the next answer satisfy the row invariant while preserving all earlier answers.
-/

namespace RoomProbe

private abbrev Fixed (n : Nat) := Agent n → Finset (Agent n)

private def Agrees {n : Nat} (R : Fixed n) (I J : Instance n) : Prop :=
  ∀ a b, b ∈ R a → J.rank a b = I.rank a b

private def Good {n : Nat} (R : Fixed n) (I : Instance n) : Prop :=
  ∀ a, a ∈ R a ∧ ((R a).card ≤ n / 8 + 1 → ∀ b ∈ R a, b ≠ a →
    n + n / 8 ≤ (I.rank a b).val ∨ Forward a b)

private def mark {n : Nat} (R : Fixed n) (a b : Agent n) : Fixed n :=
  Function.update R a (insert b (R a))

private theorem mem_mark {n : Nat} (R : Fixed n) (a b x y : Agent n) :
    y ∈ mark R a b x ↔ (x = a ∧ y = b) ∨ y ∈ R x := by
  unfold mark
  by_cases hx : x = a
  · subst x
    rw [Function.update_self, Finset.mem_insert]
    simp
  · rw [Function.update_of_ne hx]
    simp [hx]

private theorem good_mark {n : Nat} {R : Fixed n} {I J : Instance n} {a b : Agent n}
    (hI : Good R I) (hJ : Agrees R I J)
    (hnew : (R a).card ≤ n / 8 + 1 → b ∉ R a →
      n + n / 8 ≤ (J.rank a b).val ∨ Forward a b) :
    Good (mark R a b) J := by
  intro x
  have sub : R x ⊆ mark R a b x :=
    fun y hy => (mem_mark R a b x y).mpr (Or.inr hy)
  refine ⟨sub (hI x).1, ?_⟩
  intro hcard y hy hyx
  have hsmall := Nat.le_trans (Finset.card_le_card sub) hcard
  by_cases h : y ∈ R x
  · rw [hJ x y h]
    exact (hI x).2 hsmall y h hyx
  · obtain ⟨rfl, rfl⟩ := ((mem_mark R a b x y).mp hy).resolve_right h
    exact hnew hsmall h

/-- The n - 1 forward names are distinct, so a row within the cap has one free. -/
private theorem fresh_forward {n : Nat} (hn : 8 ≤ n) (a : Agent n)
    (S : Finset (Agent n)) (hs : S.card ≤ n / 8 + 1) :
    ∃ b : Agent n, b ∉ S ∧ Forward a b := by
  have ha := a.isLt
  have hex : ∀ i : Fin (n - 1), ∃ b : Agent n,
      b.val = a.val + (i.val + 1) ∨ b.val + 2 * n = a.val + (i.val + 1) := by
    intro i
    have hi := i.isLt
    by_cases h : a.val + (i.val + 1) < 2 * n
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · refine ⟨⟨a.val + (i.val + 1) - 2 * n, by omega⟩, Or.inr ?_⟩
      change a.val + (i.val + 1) - 2 * n + 2 * n = a.val + (i.val + 1)
      omega
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  apply Classical.byContradiction
  intro hnone
  have all : ∀ i, f i ∈ S := by
    intro i
    have hi := i.isLt
    apply Classical.byContradiction
    intro h
    exact hnone ⟨f i, h, i.val + 1, by omega, by omega, hf i⟩
  have inj : Function.Injective f := by
    intro i j h
    have h1 := hf i
    have h2 := hf j
    rw [h] at h1
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    omega
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) f
    (fun i _ => Finset.mem_coe.mpr (all i)) (fun _ _ _ _ h => inj h)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Swap two still-free names in one row and keep all fixed entries unchanged. -/
private theorem transpose_free {n : Nat} {R : Fixed n} {I : Instance n}
    (hI : Good R I) (a b c : Agent n) (hb : b ∉ R a) (hc : c ∉ R a) :
    ∃ J : Instance n, Agrees R I J ∧ J.rank a b = I.rank a c := by
  let g := Function.update I.rank a ((Equiv.swap b c).trans (I.rank a))
  have kept : ∀ x y, y ∈ R x → g x y = I.rank x y := by
    intro x y hy
    by_cases hx : x = a
    · subst x
      have hyb : y ≠ b := fun h => hb (h ▸ hy)
      have hyc : y ≠ c := fun h => hc (h ▸ hy)
      unfold g
      rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hyb hyc]
    · unfold g
      rw [Function.update_of_ne hx]
  have hself : ∀ x, (g x x).val = 0 := by
    intro x
    rw [kept x x (hI x).1, I.self]
  refine ⟨⟨g, hself⟩, kept, ?_⟩
  change g a b = I.rank a c
  unfold g
  rw [Function.update_self, Equiv.trans_apply, Equiv.swap_apply_left]

/-- A new rank query in a small row can always receive a high numerical rank. -/
private theorem respond_rank {n : Nat} (hn : 8 ≤ n) {R : Fixed n} {I : Instance n}
    (hI : Good R I) (a b : Agent n) :
    ∃ J : Instance n, Agrees R I J ∧ Good (mark R a b) J := by
  by_cases h : (R a).card ≤ n / 8 + 1 ∧ b ∉ R a
  · have hc : ((R a).image (I.rank a)).card < n - n / 8 := by
      have h1 := Finset.card_image_le (s := R a) (f := I.rank a)
      have h2 := h.1
      omega
    obtain ⟨r, hr, -, hfree⟩ := exists_fresh ((R a).image (I.rank a))
      (n + n / 8) (n - n / 8) (by omega) hc
    have hsym : (I.rank a).symm r ∉ R a := by
      intro hm
      exact hfree (Finset.mem_image.mpr ⟨_, hm, (I.rank a).apply_symm_apply r⟩)
    obtain ⟨J, hJ, hval⟩ := transpose_free hI a b _ h.2 hsym
    refine ⟨J, hJ, good_mark hI hJ ?_⟩
    intro _ _
    rw [hval, Equiv.apply_symm_apply]
    exact Or.inl hr
  · have same : Agrees R I I := fun _ _ _ => rfl
    exact ⟨I, same, good_mark hI same (fun h1 h2 => False.elim (h ⟨h1, h2⟩))⟩

/-- A new position query in a small row can always receive a forward name. -/
private theorem respond_name {n : Nat} (hn : 8 ≤ n) {R : Fixed n} {I : Instance n}
    (hI : Good R I) (a p : Agent n) :
    ∃ J : Instance n, Agrees R I J ∧ Good (mark R a ((J.rank a).symm p)) J := by
  by_cases h : (R a).card ≤ n / 8 + 1 ∧ (I.rank a).symm p ∉ R a
  · obtain ⟨b, hb, hforward⟩ := fresh_forward hn a (R a) h.1
    obtain ⟨J, hJ, hval⟩ := transpose_free hI a b _ hb h.2
    have hname : (J.rank a).symm p = b := by
      rw [Equiv.symm_apply_eq, hval, Equiv.apply_symm_apply]
    refine ⟨J, hJ, ?_⟩
    rw [hname]
    exact good_mark hI hJ (fun _ _ => Or.inr hforward)
  · have same : Agrees R I I := fun _ _ _ => rfl
    exact ⟨I, same, good_mark hI same (fun h1 h2 => False.elim (h ⟨h1, h2⟩))⟩

/-- Process a tree starting with an arbitrary valid prefix. Further answers never change
the prefix. In the final instance, the fixed sets are exactly the union of that prefix and
the entries the algorithm actually probes. -/
private theorem follow_tree {n : Nat} (hn : 8 ≤ n) (T : Algo n)
    (R : Fixed n) (I : Instance n) (hI : Good R I) :
    ∃ (J : Instance n) (S : Fixed n), Agrees R I J ∧ Good S J ∧
      ∀ x y, y ∈ S x ↔ Algo.Probed J T x y ∨ y ∈ R x := by
  induction T generalizing R I with
  | out f =>
    refine ⟨I, R, fun _ _ _ => rfl, hI, ?_⟩
    intro x y
    change y ∈ R x ↔ False ∨ y ∈ R x
    exact ⟨Or.inr, fun h => h.resolve_left id⟩
  | rankOf a b k ih =>
    obtain ⟨P, hp, hgood⟩ := respond_rank hn hI a b
    obtain ⟨J, S, hag, hJ, hS⟩ := ih (P.rank a b) (mark R a b) P hgood
    have heq : J.rank a b = P.rank a b :=
      hag a b ((mem_mark R a b a b).mpr (Or.inl ⟨rfl, rfl⟩))
    refine ⟨J, S, ?_, hJ, ?_⟩
    · intro x y h
      exact (hag x y ((mem_mark R a b x y).mpr (Or.inr h))).trans (hp x y h)
    · intro x y
      rw [hS, mem_mark, Algo.probed_rankOf, heq]
      exact or_left_comm.trans or_assoc.symm
  | nameAt a p k ih =>
    obtain ⟨P, hp, hgood⟩ := respond_name hn hI a p
    let b := (P.rank a).symm p
    obtain ⟨J, S, hag, hJ, hS⟩ := ih b (mark R a b) P hgood
    have hkeep : J.rank a b = P.rank a b :=
      hag a b ((mem_mark R a b a b).mpr (Or.inl ⟨rfl, rfl⟩))
    have heq : (J.rank a).symm p = b := by
      rw [Equiv.symm_apply_eq, hkeep]
      exact ((P.rank a).apply_symm_apply p).symm
    refine ⟨J, S, ?_, hJ, ?_⟩
    · intro x y h
      exact (hag x y ((mem_mark R a b x y).mpr (Or.inr h))).trans (hp x y h)
    · intro x y
      rw [hS, mem_mark, Algo.probed_nameAt, heq]
      exact or_left_comm.trans or_assoc.symm

/-- Every deterministic decision tree has a genuine input realizing the invariant.
There is no correctness or probe-budget assumption on the tree. -/
theorem adversary_succeeds {n : Nat} (hn : 8 ≤ n) : AdversarySucceeds n := by
  classical
  intro T
  let zero : Agent n := ⟨0, by omega⟩
  let I : Instance n := ⟨fun a => Equiv.swap a zero, by
    intro a
    rw [Equiv.swap_apply_left]⟩
  let R : Fixed n := fun a => {a}
  have hI : Good R I := by
    intro a
    refine ⟨Finset.mem_singleton_self a, ?_⟩
    intro _ b hb hne
    exact False.elim (hne (Finset.mem_singleton.mp hb))
  obtain ⟨J, S, -, hJ, hS⟩ := follow_tree hn T R I hI
  refine ⟨J, ?_⟩
  intro a hcard b r hba hr
  have hsub : S a ⊆ insert a (revealed (Algo.knowledge J T) a) := by
    intro y hy
    by_cases hya : y = a
    · exact Finset.mem_insert.mpr (Or.inl hya)
    have hprobe := ((hS a y).mp hy).resolve_right
      (fun h => hya (Finset.mem_singleton.mp h))
    apply Finset.mem_insert_of_mem
    apply mem_revealed.mpr
    refine ⟨hya, J.rank a y, ?_⟩
    rw [Algo.knowledge_apply, ite_eq_left hprobe]
  have hsize : (S a).card ≤ n / 8 + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le a (revealed (Algo.knowledge J T) a)
    omega
  rw [Algo.knowledge_apply] at hr
  by_cases hprobe : Algo.Probed J T a b
  · rw [ite_eq_left hprobe] at hr
    rw [← Option.some.inj hr]
    exact (hJ a).2 hsize b ((hS a b).mpr (Or.inl hprobe)) hba
  · rw [ite_eq_right hprobe] at hr
    cases hr

/-- Every correct deterministic decision tree for (n - 1)-stability on 2n agents
needs at least n²/32 probes on some instance, even with access to both oracle directions. -/
theorem worst_case_probes {n : Nat} (hn : 8 ≤ n) (T : Algo n) (hT : Correct T) :
    ∃ I : Instance n, n * n ≤ 32 * (Algo.run I T).2 :=
  worst_case_probes_of_adversary hn (adversary_succeeds hn) T hT

end RoomProbe

#print axioms RoomProbe.adversary_succeeds
#print axioms RoomProbe.worst_case_probes
