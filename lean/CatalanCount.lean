import CatalanExpand
import CatalanTransport
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.SetTheory.Cardinal.Finite

/-! Read the full descent vector and the number of runs of each
letter directly from the level code. -/
namespace CatalanReturn
open List

def delta (i j : ℕ) : ℕ := if j = i then 1 else 0

def bottoms (v : Word) (i : ℕ) : ℕ := stat (delta i) v

def digit (z : LevelCode) (i : ℕ) : ℕ × Bool := (z[i]?).getD (0,false)

def degreeAt (z : LevelCode) (i : ℕ) : ℕ := (digit z i).1 + (digit z i).2.toNat

def previous {α : Type*} (base : α) (f : ℕ → α) : ℕ → α
  | 0 => base
  | i+1 => f i

def incoming (z : LevelCode) : ℕ → ℕ := previous 0 (fun i => (digit z i).1)
def leftBit (z : LevelCode) : ℕ → Bool := previous false (fun i => (digit z i).2)

theorem digit_after (z : LevelCode) {i : ℕ} (hi : z.length ≤ i) :
    digit z i = (0,false) := by
  simp [digit,getElem?_eq_none hi]

theorem zero_mass (w : Word) : mass (fun _ => 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (Nat.zero_add _).trans ih

theorem zero_stat (w : Word) : stat (fun _ => 0) w = 0 := by
  suffices ∀ m, drops (fun _ => 0) m w = 0 from this 0
  induction w with
  | nil => intro m; rfl
  | cons x w ih => intro m; simp [drops,ih]

theorem delta_count (w : Word) (i : ℕ) : mass (delta i) w = w.count i := mass_count i w

theorem delta_step (i : ℕ) : (fun j => delta (i+1) (j+1)) = delta i := by
  funext j; simp [delta]

theorem delta_zero : (fun j => delta 0 (j+1)) = fun _ => 0 := by
  funext j; simp [delta]

theorem read_bottoms (s : Bool) (z : LevelCode) (i : ℕ) :
    bottoms (readCode s z) i = degreeAt z i := by
  induction z generalizing i with
  | nil => simp [bottoms,readCode,stat,drops,degreeAt,digit]
  | cons e z ih =>
    obtain ⟨q,r⟩ := e
    have hg := read_good s z
    rw [bottoms,readCode,stat_layer _ _ _ _ hg.1 hg.2.2.2]
    cases i with
    | zero =>
      rw [delta_zero,zero_stat]
      simp [delta,degreeAt,digit]
    | succ i =>
      rw [delta_step]
      change bottoms (readCode s z) i + _ = _
      rw [ih]
      simp [delta,degreeAt,digit]

theorem read_count (s : Bool) (z : LevelCode) (i : ℕ) :
    (readCode s z).count i =
      if i ≤ z.length then 1 + degreeAt z i + incoming z i else 0 := by
  induction z generalizing i with
  | nil =>
    cases i <;> simp [readCode,degreeAt,digit,incoming,previous]
  | cons e z ih =>
    obtain ⟨q,r⟩ := e
    rw [← delta_count,readCode,mass_layer]
    cases i with
    | zero =>
      rw [delta_zero,zero_mass]
      cases r <;> simp [degreeAt,digit,incoming,previous,delta,mass,bit,Nat.add_assoc]
    | succ i =>
      rw [delta_step,delta_count,ih]
      have hb : mass (delta (i+1)) (bit r) = 0 := by
        cases r <;> simp [bit,delta,mass]
      rw [hb]
      cases i with
      | zero => simp [degreeAt,digit,incoming,previous,delta]
      | succ i =>
        simp [degreeAt,digit,incoming,previous,delta]

theorem read_count_pos (s : Bool) (z : LevelCode) (i : ℕ) :
    0 < (readCode s z).count i ↔ i ≤ z.length := by
  rw [read_count]
  split <;> omega

theorem read_bit_sum (z : LevelCode) (i : ℕ) :
    (leftBit z i).toNat + incoming z i = previous 0 (degreeAt z) i := by
  cases i <;> simp [degreeAt,leftBit,incoming,previous,Nat.add_comm]

theorem digit_ext {z z' : LevelCode} (hl : z.length = z'.length)
    (hd : degreeAt z = degreeAt z') (hb : ∀ i ≤ z.length, leftBit z i = leftBit z' i) :
    z = z' := by
  apply List.ext_getElem hl
  intro i hi hi'
  have he := hb (i+1) hi
  have hx := congrFun hd i
  simp only [leftBit,previous,degreeAt,digit,getElem?_eq_getElem hi,
    getElem?_eq_getElem hi',Option.getD_some] at he hx
  rw [he] at hx
  exact Prod.ext (Nat.add_right_cancel hx) he

end CatalanReturn


/-! Specification of the finite-content class by independent level data. -/
namespace CatalanReturn
open List

def Joint (s : Bool) (a d : ℕ → ℕ) :=
  { v : Word // Cat v ∧ Avoid (pattern s) v ∧ v ≠ [] ∧
     (∀ i, v.count i = a i) ∧ bottoms v = d }

def Frame (s : Bool) (m : ℕ) (a d : ℕ → ℕ) :=
  { z : LevelCode × Bundle // z.1.length = m ∧ degreeAt z.1 = d ∧
     Sized (readCode s z.1) z.2 ∧
     ∀ i, (z.2 i).length + (z.2 i).sum = a i }

theorem Runs.count_pos {w v : Word} {b : Bundle} (h : Runs w b v) (i : ℕ) :
    0 < v.count i ↔ 0 < w.count i := by
  rw [h.count]
  by_cases he : w.count i = 0
  · have he' := length_eq_zero_iff.mp ((h.sized i).trans he)
    simp [he,he']
  · omega

def getRuns (s : Bool) (v : Word) : LevelCode × Bundle :=
  (getCode s (parseRuns v).1,(parseRuns v).2)

theorem getRuns_spec {s : Bool} {v : Word} (hc : Cat v)
    (ha : Avoid (pattern s) v) (hn : v ≠ []) :
    Runs (readCode s (getRuns s v).1) (getRuns s v).2 v := by
  have h := runs_parse v
  simp only [getRuns,read_code (h.good hc ha hn)]
  exact h

theorem Runs.getRuns_eq {s : Bool} {z : LevelCode} {b : Bundle} {v : Word}
    (h : Runs (readCode s z) b v) : getRuns s v = (z,b) := by
  simp only [getRuns,h.parsed,code_read]

variable {s : Bool} {m : ℕ} {a d : ℕ → ℕ}

theorem frame_of_joint (ha : ∀ i, 0 < a i ↔ i ≤ m)
    (v : Joint s a d) {z : LevelCode} {b : Bundle} (h : Runs (readCode s z) b v.val) :
    z.length = m ∧ degreeAt z = d ∧ Sized (readCode s z) b ∧
    ∀ i, (b i).length + (b i).sum = a i := by
  have hsize (i : ℕ) : i ≤ z.length ↔ i ≤ m := by
    rw [← read_count_pos s, ← h.count_pos, v.property.2.2.2.1, ha]
  refine ⟨Nat.le_antisymm ((hsize _).mp le_rfl) ((hsize _).mpr le_rfl), ?_, h.sized, ?_⟩
  · funext i
    rw [← read_bottoms s, ← v.property.2.2.2.2]
    exact (h.stat_eq (delta i)).symm
  · intro i
    rw [h.sized,← h.count, v.property.2.2.2.1]

def jointToFrame (ha : ∀ i, 0 < a i ↔ i ≤ m) (v : Joint s a d) : Frame s m a d :=
  ⟨getRuns s v.val, frame_of_joint ha v
    (getRuns_spec v.property.1 v.property.2.1 v.property.2.2.1)⟩

theorem frame_runs (z : Frame s m a d) :
    Runs (readCode s z.val.1) z.val.2 (expand (readCode s z.val.1) z.val.2) :=
  runs_expand (read_good s z.val.1).2.1 z.property.2.2.1

def frameToJoint (z : Frame s m a d) : Joint s a d := by
  let h := frame_runs z
  have hg := read_good s z.val.1
  refine ⟨expand (readCode s z.val.1) z.val.2, h.cat.mpr hg.1,
    (h.avoid s).mpr hg.2.2.1, fun he => hg.2.2.2 (h.isEmpty.mpr he), ?_, ?_⟩
  · intro i
    rw [h.count,← h.sized,z.property.2.2.2]
  · funext i
    exact (h.stat_eq (delta i)).trans ((read_bottoms s z.val.1 i).trans
      (congrFun z.property.2.1 i))

def frameEquiv (s : Bool) (d : ℕ → ℕ) (ha : ∀ i, 0 < a i ↔ i ≤ m) :
    Joint s a d ≃ Frame s m a d where
  toFun := jointToFrame ha
  invFun := frameToJoint
  left_inv := fun v => Subtype.ext
    (getRuns_spec v.property.1 v.property.2.1 v.property.2.2.1).expanded
  right_inv := fun z => Subtype.ext (frame_runs z).getRuns_eq

end CatalanReturn


/-! The terminal choice made one level earlier affects just one queue.
Every tuple of valid queues and incoming bits is realized uniquely. -/
namespace CatalanReturn
open List

abbrev Entry (A D P : ℕ) :=
  { e : Bool × List ℕ // e.1.toNat ≤ P ∧ e.2.length + e.1.toNat = 1 + D + P ∧
    e.2.sum + e.2.length = A }

abbrev Entries (m : ℕ) (a d : ℕ → ℕ) :=
  (i : Fin (m+1)) → Entry (a i) (d i) (previous 0 d i)

variable {m : ℕ} {a d : ℕ → ℕ} {s : Bool}

def toEntries (z : Frame s m a d) : Entries m a d := by
  intro i
  have hi : i.val ≤ z.val.1.length := by rw [z.property.1]; exact Nat.le_of_lt_succ i.isLt
  have he := read_bit_sum z.val.1 i
  rw [z.property.2.1] at he
  have hr := z.property.2.2.1 i
  rw [read_count,ite_eq_left hi,z.property.2.1] at hr
  have hv := z.property.2.2.2 i
  exact ⟨(leftBit z.val.1 i,z.val.2 i), by dsimp; omega, by dsimp; omega,
    (Nat.add_comm _ _).trans hv⟩

theorem toEntries_inj (s : Bool) (m : ℕ) (a d : ℕ → ℕ) :
    Function.Injective (@toEntries m a d s) := by
  intro z y he
  have eq (i : ℕ) (hi : i ≤ m) :
      (leftBit z.val.1 i,z.val.2 i) = (leftBit y.val.1 i,y.val.2 i) :=
    congrArg Subtype.val (congrFun he ⟨i, Nat.lt_succ_of_le hi⟩)
  apply Subtype.ext
  apply Prod.ext
  · apply digit_ext (z.property.1.trans y.property.1.symm)
      (z.property.2.1.trans y.property.2.1.symm)
    intro i hi
    rw [z.property.1] at hi
    exact congrArg Prod.fst (eq i hi)
  · funext i
    by_cases hi : i ≤ m
    · exact congrArg Prod.snd (eq i hi)
    · have hz (x : Frame s m a d) : x.val.2 i = [] := by
        apply length_eq_zero_iff.mp
        rw [x.property.2.2.1,read_count,x.property.1,ite_eq_right hi]
      exact (hz z).trans (hz y).symm

def entryAt (e : Entries m a d) (i : ℕ) : Bool × List ℕ :=
  if h : i < m+1 then (e ⟨i,h⟩).val else (false,[])

theorem entry_at (e : Entries m a d) (i : Fin (m+1)) : entryAt e i = (e i).val := by
  simp [entryAt,i.isLt]

theorem entry_valid (e : Entries m a d) (i : ℕ) (hi : i ≤ m) :
    (entryAt e i).1.toNat ≤ previous 0 d i ∧
    (entryAt e i).2.length + (entryAt e i).1.toNat = 1 + d i + previous 0 d i ∧
    (entryAt e i).2.sum + (entryAt e i).2.length = a i := by
  simp only [entryAt,dite_eq_left (Nat.lt_succ_of_le hi)]
  exact (e ⟨i,Nat.lt_succ_of_le hi⟩).property

def makeCode (e : Entries m a d) : LevelCode :=
  List.ofFn fun i : Fin m => (d i - (entryAt e (i.val+1)).1.toNat, (entryAt e (i.val+1)).1)

theorem makeCode_length (e : Entries m a d) : (makeCode e).length = m := by
  simp [makeCode]

theorem makeCode_digit (e : Entries m a d) {i : ℕ} (hi : i < m) :
    digit (makeCode e) i = (d i - (entryAt e (i+1)).1.toNat,(entryAt e (i+1)).1) := by
  simp [digit,makeCode,hi]

theorem makeCode_degrees (hd : ∀ i, m ≤ i → d i = 0) (e : Entries m a d) :
    degreeAt (makeCode e) = d := by
  funext i
  rw [degreeAt]
  by_cases hi : i < m
  · rw [makeCode_digit e hi]
    exact Nat.sub_add_cancel (entry_valid e (i+1) hi).1
  · rw [digit_after _ (by rw [makeCode_length]; omega), hd i (by omega)]
    rfl

theorem makeCode_bit (e : Entries m a d) {i : ℕ} (hi : i ≤ m) :
    leftBit (makeCode e) i = (entryAt e i).1 := by
  cases i with
  | zero =>
    have h : (entryAt e 0).1.toNat ≤ 0 := (entry_valid e 0 hi).1
    change false = _
    cases hx : (entryAt e 0).1 <;> simp [hx] at h ⊢
  | succ i =>
    rw [leftBit,previous,makeCode_digit e hi]

def fromEntries (s : Bool) (ha : ∀ i, 0 < a i ↔ i ≤ m) (hd : ∀ i, m ≤ i → d i = 0)
    (e : Entries m a d) : Frame s m a d := by
  have he := makeCode_degrees hd e
  refine ⟨(makeCode e, fun i => (entryAt e i).2), makeCode_length e, he, ?_, ?_⟩
  · intro i
    change (entryAt e i).2.length = count i (readCode s (makeCode e))
    rw [read_count,makeCode_length,he]
    by_cases hi : i ≤ m
    · rw [ite_eq_left hi]
      have ht := read_bit_sum (makeCode e) i
      rw [makeCode_bit e hi,he] at ht
      have hh := (entry_valid e i hi).2.1
      omega
    · simp [entryAt,hi,Nat.not_lt.mpr (show m+1 ≤ i by omega)]
  · intro i
    change (entryAt e i).2.length + (entryAt e i).2.sum = a i
    by_cases hi : i ≤ m
    · exact (Nat.add_comm _ _).trans (entry_valid e i hi).2.2
    · have hz : a i = 0 := by have := ha i; omega
      simp [entryAt,hz,Nat.not_lt.mpr (show m+1 ≤ i by omega)]

theorem entries_right (s : Bool) (ha : ∀ i, 0 < a i ↔ i ≤ m)
    (hd : ∀ i, m ≤ i → d i = 0) (e : Entries m a d) :
    toEntries (fromEntries s ha hd e) = e := by
  funext i
  apply Subtype.ext
  change (leftBit (makeCode e) i,(entryAt e i).2) = (e i).val
  rw [makeCode_bit e (Nat.le_of_lt_succ i.isLt),entry_at]

def entriesEquiv (s : Bool) (ha : ∀ i, 0 < a i ↔ i ≤ m)
    (hd : ∀ i, m ≤ i → d i = 0) : Frame s m a d ≃ Entries m a d where
  toFun := toEntries
  invFun := fromEntries s ha hd
  left_inv := fun z => toEntries_inj s m a d (entries_right s ha hd (toEntries z))
  right_inv := entries_right s ha hd

def jointEquiv (s : Bool) (ha : ∀ i, 0 < a i ↔ i ≤ m)
    (hd : ∀ i, m ≤ i → d i = 0) : Joint s a d ≃ Entries m a d :=
  (frameEquiv s d ha).trans (entriesEquiv s ha hd)

end CatalanReturn


/-! Counting ordered extras assigned to a fixed number of nonempty runs. -/

namespace CatalanReturn

/-- `R` runs expanded to total size `A`, recording the extra copies in run order. -/
abbrev RunExtras (A R : ℕ) :=
  { l : List ℕ // l.length = R ∧ l.sum + l.length = A }

theorem runExtras_spec (A R : ℕ) (l : List ℕ) :
    (l.length = R ∧ l.sum + l.length = A) ↔
      (l.length = R ∧ R ≤ A ∧ l.sum = A - R) := by
  constructor
  · rintro ⟨hl, hs⟩
    exact ⟨hl, by omega, by omega⟩
  · rintro ⟨hl, hRA, hs⟩
    exact ⟨hl, by omega⟩

theorem runExtras_sum_spec (A R : ℕ) (hRA : R ≤ A) (l : List ℕ) :
    (l.length = R ∧ l.sum + l.length = A) ↔
      (l.length = R ∧ l.sum = A - R) := by
  rw [runExtras_spec]
  constructor
  · rintro ⟨hl, _, hs⟩
    exact ⟨hl, hs⟩
  · rintro ⟨hl, hs⟩
    exact ⟨hl, hRA, hs⟩

theorem cuts_sum_map_succ (l : List ℕ) :
    (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem cuts_map_pred_succ (l : List ℕ) :
    (l.map Nat.succ).map Nat.pred = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, Nat.pred_succ, ih]

theorem cuts_map_succ_pred (l : List ℕ)
    (hp : ∀ x ∈ l, 0 < x) : (l.map Nat.pred).map Nat.succ = l := by
  revert hp
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro hp
    have hx : 0 < x := hp x (by simp)
    have ht : ∀ y ∈ l, 0 < y := fun y hy => hp y (by simp [hy])
    simp only [List.map_cons, Nat.succ_pred_eq_of_pos hx, ih ht]

/-- Adding one to each extra gives the positive lengths of the runs. -/
def runExtrasCompositionEquiv (A R : ℕ) :
    RunExtras A R ≃ { c : Composition A // c.length = R } where
  toFun l :=
    ⟨{ blocks := l.1.map Nat.succ
       blocks_pos := by
         intro i hi
         obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
         exact Nat.succ_pos j
       blocks_sum := (cuts_sum_map_succ l.1).trans l.2.2 },
      by simpa only [Composition.length, List.length_map] using l.2.1⟩
  invFun c :=
    ⟨c.1.blocks.map Nat.pred,
      by simpa only [List.length_map, Composition.length] using c.2,
      by
        have hm := cuts_sum_map_succ (c.1.blocks.map Nat.pred)
        rw [cuts_map_succ_pred c.1.blocks (fun _ hi => c.1.blocks_pos hi)] at hm
        exact hm.symm.trans c.1.blocks_sum⟩
  left_inv l := by
    apply Subtype.ext
    exact cuts_map_pred_succ l.1
  right_inv c := by
    apply Subtype.ext
    apply Composition.ext
    exact cuts_map_succ_pred c.1.blocks (fun _ hi => c.1.blocks_pos hi)

/-- A finite instance for the actual list subtype, including all zero-parameter cases. -/
instance runExtrasFintype (A R : ℕ) : Fintype (RunExtras A R) :=
  Fintype.ofEquiv { c : Composition A // c.length = R }
    (runExtrasCompositionEquiv A R).symm

def cutsInteriorEmbedding (A : ℕ) : Fin (A - 1) ↪ Fin (A + 1) where
  toFun j := ⟨j.1 + 1, by have hj := j.2; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.1 + 1 = j.1 + 1 at hv
    omega

theorem cuts_inverse_boundaries (A : ℕ) (s : Finset (Fin (A - 1))) :
    ((compositionAsSetEquiv A).symm s).boundaries =
      insert 0 (insert (Fin.last A) (s.map (cutsInteriorEmbedding A))) := by
  ext i
  change i ∈ {x : Fin A.succ | x = 0 ∨ x = Fin.last A ∨
    ∃ (j : Fin (A - 1)) (_hj : j ∈ s), (x : ℕ) = j + 1}.toFinset ↔ _
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_map,
    exists_prop]
  constructor
  · rintro (h | h | ⟨j, hj, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, hj, Fin.ext he.symm⟩)
  · rintro (h | h | ⟨j, hj, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, hj, congrArg Fin.val he.symm⟩)

/-- The interior cuts of a composition, indexed from zero. -/
def compositionCutsEquiv (A : ℕ) : Composition A ≃ Finset (Fin (A - 1)) :=
  (compositionEquiv A).trans (compositionAsSetEquiv A)

theorem compositionCuts_symm_length (A : ℕ) (hA : 1 ≤ A)
    (s : Finset (Fin (A - 1))) :
    ((compositionCutsEquiv A).symm s).length = s.card + 1 := by
  have hlast : Fin.last A ∉ s.map (cutsInteriorEmbedding A) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    have hv := congrArg Fin.val hj
    change j.1 + 1 = A at hv
    have hjlt := j.2
    omega
  have hzero : (0 : Fin (A + 1)) ∉
      insert (Fin.last A) (s.map (cutsInteriorEmbedding A)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have hv := congrArg Fin.val h
      change 0 = A at hv
      omega
    · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      have hv := congrArg Fin.val hj
      change j.1 + 1 = 0 at hv
      omega
  change ((compositionAsSetEquiv A).symm s).toComposition.length = s.card + 1
  rw [CompositionAsSet.toComposition_length]
  change ((compositionAsSetEquiv A).symm s).boundaries.card - 1 = s.card + 1
  rw [cuts_inverse_boundaries, Finset.card_insert_of_notMem hzero,
    Finset.card_insert_of_notMem hlast, Finset.card_map]
  omega

/-- Restricting to `R` positive blocks means choosing precisely `R - 1` cuts. -/
def fixedCompositionCutsEquiv (A R : ℕ) (hA : 1 ≤ A) (hR : 1 ≤ R) :
    { c : Composition A // c.length = R } ≃
      { s : Finset (Fin (A - 1)) // s.card = R - 1 } where
  toFun c :=
    ⟨compositionCutsEquiv A c.1, by
      have hc := compositionCuts_symm_length A hA (compositionCutsEquiv A c.1)
      rw [Equiv.symm_apply_apply] at hc
      have hl := c.2
      omega⟩
  invFun s :=
    ⟨(compositionCutsEquiv A).symm s.1, by
      rw [compositionCuts_symm_length A hA s.1, s.2]
      omega⟩
  left_inv c := by
    apply Subtype.ext
    exact (compositionCutsEquiv A).symm_apply_apply c.1
  right_inv s := by
    apply Subtype.ext
    exact (compositionCutsEquiv A).apply_symm_apply s.1

/-- The explicit stars-and-bars equivalence for ordered extras. -/
def runExtrasCutsEquiv (A R : ℕ) (hA : 1 ≤ A) (hR : 1 ≤ R) :
    RunExtras A R ≃ { s : Finset (Fin (A - 1)) // s.card = R - 1 } :=
  (runExtrasCompositionEquiv A R).trans (fixedCompositionCutsEquiv A R hA hR)

theorem runExtras_card (A R : ℕ) (hA : 1 ≤ A) (hR : 1 ≤ R) :
    Fintype.card (RunExtras A R) = Nat.choose (A - 1) (R - 1) := by
  calc
    Fintype.card (RunExtras A R) =
        Fintype.card { s : Finset (Fin (A - 1)) // s.card = R - 1 } :=
      Fintype.card_congr (runExtrasCutsEquiv A R hA hR)
    _ = Nat.choose (A - 1) (R - 1) := by
      rw [Fintype.card_finset_len, Fintype.card_fin]

theorem runExtras_card_of_lt (A R : ℕ) (h : A < R) :
    Fintype.card (RunExtras A R) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  intro l
  have hl := l.2.1
  have hs := l.2.2
  omega

/-- The guarded subtraction specification has the same finite counting type. -/
def runExtrasSubEquiv (A R : ℕ) :
    { l : List ℕ // l.length = R ∧ R ≤ A ∧ l.sum = A - R } ≃ RunExtras A R where
  toFun l := ⟨l.1, (runExtras_spec A R l.1).mpr l.2⟩
  invFun l := ⟨l.1, (runExtras_spec A R l.1).mp l.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two allowed terminal choices give the Pascal factor, including zero binomials. -/
theorem runExtras_pascal (A curr prev : ℕ) (hA : 1 ≤ A) (hp : 1 ≤ prev) :
    Fintype.card (RunExtras A (1 + curr + prev)) +
        Fintype.card (RunExtras A (1 + curr + prev - 1)) =
      Nat.choose A (curr + prev) := by
  rw [runExtras_card A (1 + curr + prev) hA (by omega),
    runExtras_card A (1 + curr + prev - 1) hA (by omega)]
  have hR : 1 + curr + prev - 1 = curr + prev := by omega
  rw [hR]
  have htop : A - 1 + 1 = A := by omega
  have hpascal := Nat.choose_succ_left (A - 1) (curr + prev) (by omega)
  rw [htop] at hpascal
  exact (Nat.add_comm _ _).trans hpascal.symm

/-- Sum of the permitted local choices: only `r = 0` when `prev = 0`. -/
def localRunFactor (A curr prev : ℕ) : ℕ :=
  if prev = 0 then Fintype.card (RunExtras A (1 + curr + prev))
  else Fintype.card (RunExtras A (1 + curr + prev)) +
    Fintype.card (RunExtras A (1 + curr + prev - 1))

theorem localRunFactor_eq (A curr prev : ℕ) (hA : 1 ≤ A) :
    localRunFactor A curr prev =
      Nat.choose (A - 1 + if prev = 0 then 0 else 1) (curr + prev) := by
  by_cases hp : prev = 0
  · simp only [localRunFactor, ite_eq_left hp]
    rw [runExtras_card A (1 + curr + prev) hA (by omega)]
    simp only [Nat.add_zero]
    congr 1
    omega
  · simp only [localRunFactor, ite_eq_right hp]
    rw [runExtras_pascal A curr prev hA (by omega)]
    congr 1
    omega

end CatalanReturn


/-! A closed product for the joint distribution of all letter counts
and all descent-bottom counts, including impossible profiles. -/
namespace CatalanReturn

def entryZero (A D : ℕ) : Entry A D 0 ≃ RunExtras A (1+D+0) where
  toFun e := by
    obtain ⟨⟨x,l⟩,hx,hl,hs⟩ := e
    exact ⟨l,by dsimp at hx hl; omega, hs⟩
  invFun l := ⟨(false,l.val), Nat.le_refl _, (Nat.add_zero _).trans l.property.1, l.property.2⟩
  left_inv e := by
    obtain ⟨⟨x,l⟩,hx,hl,hs⟩ := e
    cases x
    · rfl
    · simp at hx
  right_inv l := rfl

def entryPositive (A D P : ℕ) (hp : 1 ≤ P) :
    Entry A D P ≃ RunExtras A (1+D+P) ⊕ RunExtras A (1+D+P-1) where
  toFun e := by
    obtain ⟨⟨x,l⟩,hx,hl,hs⟩ := e
    cases x
    · exact .inl ⟨l,hl,hs⟩
    · exact .inr ⟨l,by change l.length + 1 = _ at hl; omega, hs⟩
  invFun
    | .inl l => ⟨(false,l.val),Nat.zero_le _,l.property.1,l.property.2⟩
    | .inr l => ⟨(true,l.val),hp,
        by change l.val.length + 1 = _; rw [l.property.1]; omega,l.property.2⟩
  left_inv e := by
    obtain ⟨⟨x,l⟩,hx,hl,hs⟩ := e
    cases x <;> rfl
  right_inv l := by cases l <;> rfl

instance entryFinite (A D P : ℕ) : Finite (Entry A D P) := by
  by_cases hp : P=0
  · subst P
    exact Finite.of_equiv _ (entryZero A D).symm
  · exact Finite.of_equiv _ (entryPositive A D P (by omega)).symm

theorem entry_card (A D P : ℕ) (hA : 1 ≤ A) :
    Nat.card (Entry A D P) = Nat.choose (A-1 + if P=0 then 0 else 1) (D+P) := by
  rw [← localRunFactor_eq _ _ _ hA]
  by_cases hp : P=0
  · subst P
    rw [Nat.card_congr (entryZero A D),Nat.card_eq_fintype_card,localRunFactor,
      ite_eq_left rfl]
  · rw [Nat.card_congr (entryPositive A D P (by omega)), Nat.card_sum,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,localRunFactor,ite_eq_right hp]

theorem joint_finite (s : Bool) {m : ℕ} {a d : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ↔ i ≤ m) (hd : ∀ i, m ≤ i → d i = 0) :
    Finite (Joint s a d) :=
  Finite.of_equiv _ (jointEquiv s ha hd).symm

theorem joint_card (s : Bool) {m : ℕ} {a d : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ↔ i ≤ m) (hd : ∀ i, m ≤ i → d i = 0) :
    Nat.card (Joint s a d) =
      ∏ i : Fin (m+1), Nat.choose (a i - 1 + if previous 0 d i = 0 then 0 else 1)
        (d i + previous 0 d i) := by
  rw [Nat.card_congr (jointEquiv s ha hd), Entries, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact entry_card _ _ _ ((ha i).mpr (Nat.le_of_lt_succ i.isLt))

end CatalanReturn
