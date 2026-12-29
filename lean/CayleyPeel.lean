import CayleyWords

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open scoped Classical
open Finset

abbrev Rest {ι : Type} [DecidableEq ι] (s : Finset ι) := {i : ι // i ∉ s}

variable {ι : Type} [DecidableEq ι]

/-- Put zeros at the selected positions and raise all remaining letters by one. -/
def insertZero (s : {s : Finset ι // s.Nonempty}) (f : Word (Rest s.val)) : Word ι := by
  refine ⟨fun i => if h : i ∈ s.val then 0 else (f.val ⟨i, h⟩).succ, ?_⟩
  intro i j hj
  change j < (if h : i ∈ s.val then 0 else (f.val ⟨i, h⟩).succ) at hj
  by_cases hi : i ∈ s.val
  · simp [hi] at hj
  rw [dite_eq_right hi] at hj
  cases j with
  | zero =>
    obtain ⟨k, hk⟩ := s.property
    refine ⟨k, ?_⟩
    simp [hk]
  | succ j =>
    obtain ⟨k, hk⟩ := f.property ⟨i, hi⟩ j (Nat.lt_of_succ_lt_succ hj)
    refine ⟨k.val, ?_⟩
    change (if h : k.val ∈ s.val then 0 else (f.val ⟨k.val, h⟩).succ) = j.succ
    rw [dite_eq_right k.property]
    exact congrArg Nat.succ hk

variable (s : {s : Finset ι // s.Nonempty}) (f : Word (Rest s.val))

theorem insertZero_of_mem {i : ι} (hi : i ∈ s.val) : (insertZero s f).val i = 0 :=
  dite_eq_left hi

theorem insertZero_of_notMem {i : ι} (hi : i ∉ s.val) :
    (insertZero s f).val i = (f.val ⟨i, hi⟩).succ :=
  dite_eq_right hi

@[simp] theorem insertZero_eq_zero_iff (i : ι) :
    (insertZero s f).val i = 0 ↔ i ∈ s.val := by
  by_cases hi : i ∈ s.val
  · exact iff_of_true (insertZero_of_mem s f hi) hi
  · rw [insertZero_of_notMem s f hi]
    simp [hi]

private theorem insertZero_injective :
    Function.Injective (fun p : Σ t : {t : Finset ι // t.Nonempty}, Word (Rest t.val) =>
      insertZero p.1 p.2) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  change insertZero a u = insertZero b v at h
  have hab : a = b := by
    apply Subtype.ext
    ext i
    rw [← insertZero_eq_zero_iff a u, ← insertZero_eq_zero_iff b v, h]
  subst b
  have huv : u = v := by
    apply Subtype.ext
    funext i
    have he := congrArg (fun w : Word ι => w.val i.val) h
    change (insertZero a u).val i.val = (insertZero a v).val i.val at he
    rw [insertZero_of_notMem a u i.property, insertZero_of_notMem a v i.property] at he
    exact Nat.succ.inj he
  subst v
  rfl

private theorem insertZero_surjective [Fintype ι] [Nonempty ι] :
    Function.Surjective (fun p : Σ t : {t : Finset ι // t.Nonempty}, Word (Rest t.val) =>
      insertZero p.1 p.2) := by
  intro w
  let z := univ.filter (fun i => w.val i = 0)
  have hz (i : ι) : i ∈ z ↔ w.val i = 0 := by simp [z]
  have hn : z.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_cases hi : w.val i = 0
    · exact ⟨i, (hz i).mpr hi⟩
    obtain ⟨k, hk⟩ := w.property i 0 (Nat.pos_of_ne_zero hi)
    exact ⟨k, (hz k).mpr hk⟩
  let t : {t : Finset ι // t.Nonempty} := ⟨z, hn⟩
  have hs (i : Rest t.val) : (w.val i.val).pred.succ = w.val i.val :=
    Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (fun h => i.property ((hz i.val).mpr h)))
  have hp : Packed (fun i : Rest t.val => (w.val i.val).pred) := by
    intro i j hj
    have hlt : j.succ < (w.val i.val).pred.succ := Nat.succ_lt_succ hj
    rw [hs i] at hlt
    obtain ⟨k, hk⟩ := w.property i.val j.succ hlt
    have hkn : k ∉ t.val := fun h => Nat.succ_ne_zero j (hk.symm.trans ((hz k).mp h))
    refine ⟨⟨k, hkn⟩, ?_⟩
    change (w.val k).pred = j
    rw [hk, Nat.pred_succ]
  let g : Word (Rest t.val) := ⟨fun i => (w.val i.val).pred, hp⟩
  refine ⟨⟨t, g⟩, ?_⟩
  change insertZero t g = w
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ t.val
  · exact (insertZero_of_mem t g hi).trans ((hz i).mp hi).symm
  · exact (insertZero_of_notMem t g hi).trans (hs ⟨i, hi⟩)

/-- Split off the nonempty set of zero positions, retaining the original indices. -/
def peel (ι : Type) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Word ι ≃ (Σ s : {s : Finset ι // s.Nonempty}, Word (Rest s.val)) :=
  (Equiv.ofBijective
    (fun p : Σ t : {t : Finset ι // t.Nonempty}, Word (Rest t.val) => insertZero p.1 p.2)
    ⟨insertZero_injective, insertZero_surjective⟩).symm

@[simp] theorem peel_symm_apply [Fintype ι] [Nonempty ι] :
    (peel ι).symm ⟨s, f⟩ = insertZero s f := rfl

theorem repeated_insertZero_zero :
    Repeated (insertZero s f).val 0 ↔ 2 ≤ s.val.card := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact one_lt_card_iff.mpr ⟨i, j, (insertZero_eq_zero_iff s f i).mp hi,
      (insertZero_eq_zero_iff s f j).mp hj, hij⟩
  · intro h
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp h
    exact ⟨i, j, hij, insertZero_of_mem s f hi, insertZero_of_mem s f hj⟩

theorem repeated_insertZero_succ (a : ℕ) :
    Repeated (insertZero s f).val a.succ ↔ Repeated f.val a := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hin : i ∉ s.val := fun h => Nat.succ_ne_zero a (hi.symm.trans (insertZero_of_mem s f h))
    have hjn : j ∉ s.val := fun h => Nat.succ_ne_zero a (hj.symm.trans (insertZero_of_mem s f h))
    rw [insertZero_of_notMem s f hin] at hi
    rw [insertZero_of_notMem s f hjn] at hj
    exact ⟨⟨i, hin⟩, ⟨j, hjn⟩, fun h => hij (congrArg Subtype.val h),
      Nat.succ.inj hi, Nat.succ.inj hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i.val, j.val, fun h => hij (Subtype.ext h),
      (insertZero_of_notMem s f i.property).trans (congrArg Nat.succ hi),
      (insertZero_of_notMem s f j.property).trans (congrArg Nat.succ hj)⟩

theorem heavy_insertZero [Fintype ι] :
    heavy (insertZero s f).val =
      if 2 ≤ s.val.card then insert 0 ((heavy f.val).image Nat.succ)
      else (heavy f.val).image Nat.succ := by
  ext a
  rw [mem_heavy]
  cases a with
  | zero =>
    rw [repeated_insertZero_zero]
    by_cases h : 2 ≤ s.val.card <;> simp [h]
  | succ a =>
    rw [repeated_insertZero_succ, ← mem_heavy]
    split <;> simp

theorem card_heavy_insertZero [Fintype ι] :
    (heavy (insertZero s f).val).card =
      (heavy f.val).card + (if 2 ≤ s.val.card then 1 else 0) := by
  rw [heavy_insertZero]
  have hz : 0 ∉ (heavy f.val).image Nat.succ := by simp
  have hc : ((heavy f.val).image Nat.succ).card = (heavy f.val).card :=
    card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
  by_cases h : 2 ≤ s.val.card
  · rw [ite_eq_left h, ite_eq_left h, card_insert_of_notMem hz, hc]
  · rw [ite_eq_right h, ite_eq_right h, hc, Nat.add_zero]

theorem twice_insertZero :
    Twice (insertZero s f).val ↔ s.val.card ≤ 2 ∧ Twice f.val := by
  constructor
  · intro h
    constructor
    · apply le_of_not_gt
      intro hlt
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp hlt
      have ei := insertZero_of_mem s f hi
      have ej := insertZero_of_mem s f hj
      have ek := insertZero_of_mem s f hk
      rcases h i j k (ei.trans ej.symm) (ej.trans ek.symm) with e | e | e
      · exact hij e
      · exact hjk e
      · exact hik e
    · intro i j k e₁ e₂
      have ei := insertZero_of_notMem s f i.property
      have ej := insertZero_of_notMem s f j.property
      have ek := insertZero_of_notMem s f k.property
      rcases h i.val j.val k.val
          (ei.trans ((congrArg Nat.succ e₁).trans ej.symm))
          (ej.trans ((congrArg Nat.succ e₂).trans ek.symm)) with e | e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Or.inl (Subtype.ext e))
      · exact Or.inr (Or.inr (Subtype.ext e))
  · rintro ⟨hc, hf⟩ i j k e₁ e₂
    by_cases hj : j ∈ s.val
    · have ej := insertZero_of_mem s f hj
      have hi := (insertZero_eq_zero_iff s f i).mp (e₁.trans ej)
      have hk := (insertZero_eq_zero_iff s f k).mp (e₂.symm.trans ej)
      by_cases hij : i = j
      · exact Or.inl hij
      by_cases hjk : j = k
      · exact Or.inr (Or.inl hjk)
      refine Or.inr (Or.inr ?_)
      by_contra hik
      exact (Nat.not_lt_of_ge hc) (two_lt_card_iff.mpr ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩)
    · have hi : i ∉ s.val := fun h =>
        hj ((insertZero_eq_zero_iff s f j).mp (e₁.symm.trans (insertZero_of_mem s f h)))
      have hk : k ∉ s.val := fun h =>
        hj ((insertZero_eq_zero_iff s f j).mp (e₂.trans (insertZero_of_mem s f h)))
      rw [insertZero_of_notMem s f hi, insertZero_of_notMem s f hj] at e₁
      rw [insertZero_of_notMem s f hj, insertZero_of_notMem s f hk] at e₂
      rcases hf ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ (Nat.succ.inj e₁) (Nat.succ.inj e₂) with e | e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (Or.inl (congrArg Subtype.val e))
      · exact Or.inr (Or.inr (congrArg Subtype.val e))

end CayleyAvoid
