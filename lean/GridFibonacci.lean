import GridSymmetry
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Sum

namespace Grid
open scoped Classical
noncomputable section
variable {n k : ℕ}

/-- Counting a disjoint union, allowing a logically equivalent predicate. -/
lemma card_split {α : Type} [Fintype α] (P Q T : α → Prop)
    (cover : ∀ x, T x ↔ P x ∨ Q x) (disj : ∀ x, P x → Q x → False) :
    Fintype.card {x // T x} = Fintype.card {x // P x} + Fintype.card {x // Q x} := by
  let f : {x // P x} ⊕ {x // Q x} → {x // T x}
    | .inl x => ⟨x.val,(cover _).mpr (.inl x.property)⟩
    | .inr x => ⟨x.val,(cover _).mpr (.inr x.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩) (⟨y,hy⟩|⟨y,hy⟩) e <;>
        have h : x = y := congrArg Subtype.val e <;> subst y
      · rfl
      · exact (disj x hx hy).elim
      · exact (disj x hy hx).elim
      · rfl
    · rintro ⟨x,hx⟩
      rcases (cover x).mp hx with h|h
      · exact ⟨.inl ⟨x,h⟩,rfl⟩
      · exact ⟨.inr ⟨x,h⟩,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_sum]

def Ends (n : ℕ) (q : Points k) (p : Points (n+k)) :=
  ∀ j : Fin k, p (Fin.natAdd n j) = Fin.natAdd n (q j)

def append (p : Points n) (q : Points k) : Points (n+k) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p q)).trans finSumFinEquiv

lemma append_left (p : Points n) (q : Points k) (i : Fin n) :
    append p q (Fin.castAdd k i) = Fin.castAdd k (p i) := by
  simp only [append,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left]
lemma append_right (p : Points n) (q : Points k) : Ends n q (append p q) := by
  intro j
  simp only [append,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right]

lemma append_near {p : Points n} {q : Points k} (hp : Near p) (hq : Near q) :
    Near (append p q) := by
  intro i
  refine Fin.addCases (m := n) (n := k) (fun j => ?_) (fun j => ?_) i
  · rw [append_left]
    exact hp j
  · rw [append_right p q j]
    have := hq j
    simp only [Fin.val_natAdd]
    omega

lemma remove_end {p : Points (n+k)} {q : Points k} (hp : Near p) (he : Ends n q p) :
    ∃ r : Points n, Near r ∧ append r q = p := by
  have hm (i : Fin (n+k)) (hi : n ≤ i.val) : n ≤ (p i).val := by
    let j : Fin k := ⟨i.val-n,by omega⟩
    have e : i = Fin.natAdd n j := Fin.ext (by simp [j, Nat.add_sub_of_le hi])
    rw [e,he]
    exact Nat.le_add_right _ _
  have bound (i : Fin n) : (p (Fin.castAdd k i)).val < n := by
    have b := cut p (fun x => n ≤ x.val) hm (Fin.castAdd k i)
    exact lt_of_not_ge (fun h => i.isLt.not_ge (b.mp h))
  let g : Fin n → Fin n := fun i => ⟨_,bound i⟩
  have inj : Function.Injective g := by
    intro i j e
    have ee := congrArg Fin.val e
    have h : p (Fin.castAdd k i) = p (Fin.castAdd k j) := Fin.ext ee
    have heq := congrArg Fin.val (p.injective h)
    exact Fin.ext heq
  let r := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  refine ⟨r,fun i => hp (Fin.castAdd k i),?_⟩
  apply Equiv.ext
  intro i
  refine Fin.addCases (m := n) (n := k) (fun j => ?_) (fun j => ?_) i
  · rw [append_left]
    rfl
  · exact (append_right r q j).trans (he j).symm

def ways (n : ℕ) := Fintype.card {p : Points n // Near p}

lemma end_card (n : ℕ) (q : Points k) (hq : Near q)
    (ft : Fintype {p : Points (n+k) // Near p ∧ Ends n q p}) :
    @Fintype.card {p : Points (n+k) // Near p ∧ Ends n q p} ft = ways n := by
  let _ := ft
  let f : {p : Points n // Near p} → {p : Points (n+k) // Near p ∧ Ends n q p} :=
    fun p => ⟨append p.val q,append_near p.property hq,append_right _ _⟩
  have hb : Function.Bijective f := by
    constructor
    · intro p r h
      have e : append p.val q = append r.val q := congrArg Subtype.val h
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have a := DFunLike.congr_fun e (Fin.castAdd k i)
      rw [append_left,append_left] at a
      have eq := congrArg Fin.val a
      exact Fin.ext eq
    · rintro ⟨p,hp,he⟩
      obtain ⟨r,hr,er⟩ := remove_end hp he
      exact ⟨⟨r,hr⟩,Subtype.ext er⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hb)).symm

/-- The last label is either fixed or exchanged with the penultimate label. -/
lemma last_cases {p : Points (n+2)} (hp : Near p) :
    Ends (n+1) (ident 1) p ∨ Ends n (Fin.revPerm : Points 2) p := by
  let x : Fin (n+2) := ⟨n,by omega⟩
  let y : Fin (n+2) := ⟨n+1,by omega⟩
  have hx : x.val = n := rfl
  have hy : y.val = n+1 := rfl
  by_cases e : p y = y
  · left
    intro i
    have h : Fin.natAdd (n+1) i = y := Fin.ext (by rw [Fin.val_natAdd]; omega)
    change p (Fin.natAdd (n+1) i) = Fin.natAdd (n+1) i
    rw [h,e]
  · right
    have a := hp y
    have py : p y = x := by omega
    obtain ⟨j,hj⟩ := p.surjective y
    have t := hp j
    rw [hj] at t
    have jx : j = x := by
      have jy : j ≠ y := by intro eq; subst j; contradiction
      omega
    rw [jx] at hj
    intro i
    change p (Fin.natAdd n i) = Fin.natAdd n i.rev
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi|hi
    · rw [show Fin.natAdd n i = x by apply Fin.ext; rw [Fin.val_natAdd]; omega,hj]
      apply Fin.ext
      rw [Fin.val_natAdd,Fin.val_rev]
      omega
    · rw [show Fin.natAdd n i = y by apply Fin.ext; rw [Fin.val_natAdd]; omega,py]
      apply Fin.ext
      rw [Fin.val_natAdd,Fin.val_rev]
      omega

lemma last_disjoint (p : Points (n+2)) (h : Ends (n+1) (ident 1) p)
    (g : Ends n (Fin.revPerm : Points 2) p) : False := by
  have a := h 0
  have b := g 1
  have e : Fin.natAdd (n+1) (0 : Fin 1) = Fin.natAdd n (1 : Fin 2) := by
    apply Fin.ext
    simp
  rw [e] at a
  have t := congrArg Fin.val (a.symm.trans b)
  simp [ident] at t

theorem recurrence (n : ℕ) : ways (n+2) = ways n + ways (n+1) := by
  have h1 : Near (ident 1) := by intro i; unfold ident; simp
  have h2 : Near (Fin.revPerm : Points 2) := by intro i; omega
  change Fintype.card {p : Points (n+2) // Near p} = _
  refine Eq.trans (card_split (fun p => Near p ∧ Ends n (Fin.revPerm : Points 2) p)
    (fun p => Near p ∧ Ends (n+1) (ident 1) p) Near ?_ ?_) ?_
  · intro p
    constructor
    · intro h
      rcases last_cases h with a|a
      · exact .inr ⟨h,a⟩
      · exact .inl ⟨h,a⟩
    · rintro (h|h) <;> exact h.1
  · exact fun p a b => last_disjoint p b.2 a.2
  · apply congrArg₂ Nat.add
    · exact end_card n _ h2 _
    · exact end_card (n+1) _ h1 _

lemma ways_small (n : ℕ) (hn : n ≤ 1) : ways n = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨ident n,by intro i; simp [ident]⟩,?_⟩
  intro p
  apply Subtype.ext
  apply Equiv.ext
  intro i
  omega

theorem ways_fib (n : ℕ) : ways n = Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact (ways_small 0 (by omega)).trans (by rfl)
  | one => exact (ways_small 1 (by omega)).trans (by rfl)
  | more n ih ih' => rw [recurrence, ih, ih', Nat.fib_add_two (n := n+1)]

theorem count_up (n : ℕ) :
    Fintype.card {p : Points n // Up p} = Nat.fib (n+1) :=
  (Fintype.card_congr (Equiv.subtypeEquivRight (fun p : Points n => up_iff_near p))).trans
    (ways_fib n)

theorem count_down (n : ℕ) :
    Fintype.card {p : Points n // Down p} = Nat.fib (n+1) := by
  let e : Points n ≃ Points n := ⟨flipY,flipY,flipY_twice,flipY_twice⟩
  exact (Fintype.card_congr (Equiv.subtypeEquiv e (fun p => (up_flip p).symm))).trans
    (count_up n)

end
end Grid
