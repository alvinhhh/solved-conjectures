import AnimalWords

/-! Orders in two adjacent rows. Each child requires at least d earlier parents. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

def legal (p c : ℤ) : ℕ → List ℤ → Prop
  | _, [] => True
  | d, y::w => (y = p ∧ legal p c (d-1) w) ∨ (y = c ∧ d = 0 ∧ legal p c 0 w)

abbrev Tape (p c : ℤ) (d a b : ℕ) :=
  {w : List ℤ // w.count p = a ∧ w.count c = b ∧ legal p c d w}

def ways (d a b : ℕ) : ℕ :=
  if b = 0 then 1 else if d ≤ a then (a-d+b).choose b else 0

variable {p c y : ℤ} {a b d : ℕ} {w : List ℤ}

theorem legal.mem (h : legal p c d w) (u : y ∈ w) : y = p ∨ y = c := by
  induction w generalizing d with
  | nil => contradiction
  | cons x w ih =>
    rcases mem_cons.mp u with rfl|v
    · rw [legal] at h
      rcases h with g|g
      · exact .inl g.1
      · exact .inr g.1
    · rw [legal] at h
      exact h.elim (fun g => ih g.2 v) (fun g => ih g.2.2 v)

theorem same_letters (a : w.count p = d) (all : ∀ y ∈ w, y = p) :
    w = replicate d p := by
  have t := count_eq_length.mpr (fun z hz => (all z hz).symm)
  exact eq_replicate_iff.mpr ⟨t.symm.trans a,all⟩

theorem tape_empty (ne : p ≠ c) (d a : ℕ) : Nat.card (Tape p c d a 0) = 1 := by
  have uniq (v : Tape p c d a 0) : v.val = replicate a p := by
    apply same_letters v.property.1
    intro y hy
    refine (v.property.2.2.mem hy).resolve_right ?_
    rintro rfl
    exact (count_eq_zero.mp v.property.2.1) hy
  have ok (n k : ℕ) : legal p c k (replicate n p) := by
    induction n generalizing k with
    | zero => exact trivial
    | succ n ih => rw [replicate_succ,legal]; exact .inl ⟨rfl,ih _⟩
  refine Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext ((uniq a).trans (uniq b).symm)⟩,
      ⟨replicate a p,by simp,by simp [count_replicate,ne],ok _ _⟩⟩

theorem tape_zero (ne : p ≠ c) (b : ℕ) : Nat.card (Tape p c 0 0 b) = 1 := by
  have uniq (v : Tape p c 0 0 b) : v.val = replicate b c := by
    apply same_letters v.property.2.1
    intro y hy
    refine (v.property.2.2.mem hy).resolve_left ?_
    rintro rfl
    exact (count_eq_zero.mp v.property.1) hy
  have ok : legal p c 0 (replicate b c) := by
    clear uniq
    induction b with
    | zero => exact trivial
    | succ b ih => rw [replicate_succ,legal]; exact .inr ⟨rfl,rfl,ih⟩
  refine Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext ((uniq a).trans (uniq b).symm)⟩,
      ⟨replicate b c,by simp [count_replicate,ne.symm],by simp,ok⟩⟩

def addParent (ne : p ≠ c) (d : ℕ) (v : Tape p c (d-1) a b) :
    Tape p c d (a+1) b :=
  ⟨p::v.val,by rw [count_cons_self,v.property.1],
    by rw [count_cons_of_ne ne,v.property.2.1],by rw [legal]; exact .inl ⟨rfl,v.property.2.2⟩⟩

def addChild (ne : p ≠ c) (v : Tape p c 0 a b) : Tape p c 0 a (b+1) :=
  ⟨c::v.val,by rw [count_cons_of_ne ne.symm,v.property.1],
    by rw [count_cons_self,v.property.2.1],by rw [legal]; exact .inr ⟨rfl,rfl,v.property.2.2⟩⟩

theorem split_tape (ne : p ≠ c) (a b : ℕ) :
    Function.Bijective (Sum.elim (addChild ne) (addParent ne 0) :
        Tape p c 0 (a+1) b ⊕ Tape p c 0 a (b+1) → Tape p c 0 (a+1) (b+1)) := by
  constructor
  · rintro (u|u) (v|v) e <;> simp [addChild,addParent,ne,ne.symm] at e ⊢
    · exact Subtype.ext e
    · exact Subtype.ext e
  · rintro ⟨_|⟨y,w⟩,ha,hb,h⟩
    · simp at ha
    rw [legal] at h
    rcases h with ⟨rfl,g⟩|⟨rfl,_,g⟩
    · rw [count_cons_self,Nat.succ.injEq] at ha
      rw [count_cons_of_ne ne] at hb
      exact ⟨.inr ⟨w,ha,hb,g⟩,rfl⟩
    · rw [count_cons_self,Nat.succ.injEq] at hb
      rw [count_cons_of_ne ne.symm] at ha
      exact ⟨.inl ⟨w,ha,hb,g⟩,rfl⟩

theorem unrestricted (ne : p ≠ c) (a b : ℕ) :
    Nat.card (Tape p c 0 a b) = (a+b).choose b := by
  induction a generalizing b with
  | zero => simpa using tape_zero ne b
  | succ a ih =>
    induction b with
    | zero => simpa using tape_empty ne 0 (a+1)
    | succ b jh =>
      have : Finite (Tape p c 0 (a+1) b) :=
        (Nat.card_pos_iff.mp (by rw [jh]; exact Nat.choose_pos (by omega))).2
      have : Finite (Tape p c 0 a (b+1)) :=
        (Nat.card_pos_iff.mp (by rw [ih]; exact Nat.choose_pos (by omega))).2
      rw [← Nat.card_congr (Equiv.ofBijective _ (split_tape ne a b)),
          Nat.card_sum,jh,ih,show a+1+b = a+(b+1) by omega,
          show a+1+(b+1) = (a+(b+1)).succ by omega]
      exact (Nat.choose_succ_succ (a+(b+1)) b).symm

theorem tape_count (ne : p ≠ c) (d a b : ℕ) :
    Nat.card (Tape p c d a b) = ways d a b := by
  cases b with
  | zero => exact tape_empty ne d a
  | succ b =>
    induction d generalizing a with
    | zero => simpa [ways] using unrestricted ne a (b+1)
    | succ d ih =>
      cases a with
      | zero =>
        have : IsEmpty (Tape p c (d+1) 0 (b+1)) := by
          constructor
          rintro ⟨_|⟨y,w⟩,ha,hb,h⟩
          · simp at hb
          rw [legal] at h
          rcases h with ⟨rfl,_⟩|⟨_,e,_⟩
          · simp at ha
          · omega
        simp [ways]
      | succ a =>
        have bij : Function.Bijective (addParent (a:=a) (b:=b+1) ne (d+1)) := by
          constructor
          · intro u v e
            exact Subtype.ext (cons.inj (congrArg Subtype.val e)).2
          · rintro ⟨_|⟨y,w⟩,ha,hb,h⟩
            · simp at hb
            rw [legal] at h
            rcases h with ⟨rfl,g⟩|⟨_,e,_⟩
            · rw [count_cons_self,Nat.succ.injEq] at ha
              rw [count_cons_of_ne ne] at hb
              exact ⟨⟨w,ha,hb,g⟩,rfl⟩
            · omega
        rw [← Nat.card_congr (Equiv.ofBijective _ bij)]
        simpa [ways] using ih a

end DirectedAnimals.Quota
