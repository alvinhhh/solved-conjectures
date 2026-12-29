import Mathlib.Data.List.Basic

/-! First returns of Catalan words, with descents counted by the lower letter. -/
namespace CatalanReturn
open List

abbrev Word := List ℕ

def Fits : ℕ → Word → Prop
  | _, [] => True
  | m, x :: w => x ≤ m ∧ Fits (x+1) w

def Cat (w : Word) := Fits 0 w

def Flat (w : Word) := ∀ x ∈ w, x = 0

def Binary (w : Word) := ∀ x ∈ w, x ≤ 1

def liftWord (w : Word) : Word := w.map Nat.succ

def node (u v : Word) : Word := 0 :: (liftWord u ++ v)

def cut : Word → Word × Word
  | [] => ([],[])
  | 0 :: w => ([],0 :: w)
  | (a+1) :: w => (a :: (cut w).1, (cut w).2)

theorem cat_nil : Cat [] := by trivial

theorem first_zero {w : Word} (h : Cat w) (hne : w ≠ []) : ∃ v, w = 0 :: v := by
  cases w with
  | nil => contradiction
  | cons a t =>
    have ht : a ≤ 0 := h.1
    exact ⟨t, by rw [show a = 0 by omega]⟩

theorem fits_mono {w : Word} {a b : ℕ} (h : Fits a w) (hle : a ≤ b) : Fits b w := by
  cases w with
  | nil => trivial
  | cons x t => exact ⟨Nat.le_trans h.1 hle, h.2⟩

theorem cut_lift (u : Word) {v : Word} (hv : Cat v) : cut (liftWord u ++ v) = (u,v) := by
  induction u with
  | nil =>
    by_cases h : v = []
    · subst v; rfl
    obtain ⟨t,rfl⟩ := first_zero hv h
    rfl
  | cons x u ih =>
    change (x :: (cut (liftWord u ++ v)).1, (cut (liftWord u ++ v)).2) = _
    rw [ih]

theorem node_inj {u v w t : Word} (hv : Cat v) (ht : Cat t)
    (h : node u v = node w t) : u = w ∧ v = t := by
  have hh : liftWord u ++ v = liftWord w ++ t := (List.cons.inj h).2
  have he := congrArg cut hh
  rw [cut_lift _ hv, cut_lift _ ht] at he
  exact Prod.mk.inj he

theorem fits_lift {u v : Word} {m : ℕ} (hu : Fits m u) (hv : Cat v) :
    Fits (m+1) (liftWord u ++ v) := by
  induction u generalizing m with
  | nil => exact fits_mono hv (Nat.zero_le _)
  | cons a u ih => exact ⟨Nat.succ_le_succ hu.1, ih hu.2⟩

theorem make_cat {u v : Word} (hu : Cat u) (hv : Cat v) :
    Cat (node u v) := ⟨Nat.le_refl 0, fits_lift hu hv⟩

theorem cut_spec (w : Word) {m : ℕ} (h : Fits (m+1) w) :
    w = liftWord (cut w).1 ++ (cut w).2 ∧ Fits m (cut w).1 ∧ Cat (cut w).2 := by
  induction w generalizing m with
  | nil => exact ⟨rfl, trivial, cat_nil⟩
  | cons a t ih =>
    cases a with
    | zero => exact ⟨rfl, trivial, ⟨Nat.le_refl 0,h.2⟩⟩
    | succ a =>
      obtain ⟨he,hl,hr⟩ := ih (m := a+1) h.2
      exact ⟨congrArg (List.cons (a+1)) he, ⟨Nat.le_of_succ_le_succ h.1,hl⟩,hr⟩

theorem first_return {w : Word} (hw : Cat w) (hne : w ≠ []) :
    ∃ u v, w = node u v ∧ Cat u ∧ Cat v := by
  obtain ⟨t,rfl⟩ := first_zero hw hne
  obtain ⟨he,hu,hv⟩ := cut_spec t (m := 0) hw.2
  exact ⟨_,_,congrArg (List.cons 0) he,hu,hv⟩

theorem node_length (u v : Word) : (node u v).length = u.length + v.length + 1 := by
  simp [node, liftWord]

theorem node_flat {u v : Word} : Flat (node u v) ↔ u = [] ∧ Flat v := by
  cases u with
  | nil => simp [Flat, node, liftWord]
  | cons a u => simp [Flat, node, liftWord]

theorem flat_rep {w : Word} (hw : Flat w) : w = replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [length_cons, replicate_succ]
    exact congrArg₂ List.cons (hw a (by simp)) (ih (fun x h => hw x (by simp [h])))

theorem flat_zero (n : ℕ) : Flat (replicate n 0) := by
  intro x hx
  exact (mem_replicate.mp hx).2

theorem flat_cat {w : Word} (hw : Flat w) : Cat w := by
  induction w with
  | nil => exact cat_nil
  | cons a w ih =>
    have ha := hw a (by simp)
    subst a
    exact ⟨Nat.le_refl 0, fits_mono (ih (fun x hx => hw x (by simp [hx]))) (Nat.zero_le _)⟩

theorem zero_mem {w : Word} (h : Cat w) (hn : w ≠ []) : 0 ∈ w := by
  obtain ⟨v,rfl⟩ := first_zero h hn
  simp

theorem has01 {w : Word} (hw : Cat w) (hf : ¬ Flat w) : [0,1] <+ w := by
  induction w with
  | nil => exact False.elim (hf (by simp [Flat]))
  | cons a t ih =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hw.1
    subst a
    cases t with
    | nil => exact False.elim (hf (by simp [Flat]))
    | cons b t =>
      have hb : b ≤ 1 := hw.2.1
      by_cases he : b = 0
      · subst b
        exact (ih ⟨Nat.le_refl 0,hw.2.2⟩ (fun h => hf (by simpa [Flat] using h))).cons 0
      · rw [show b=1 by omega]
        exact (Sublist.refl [0,1]).trans (sublist_append_left [0,1] t)

theorem has12_from {w : Word} (hw : Fits 1 w) (hf : ¬ Binary w) : [1,2] <+ w := by
  induction w with
  | nil => exact False.elim (hf (by simp [Binary]))
  | cons a t ih =>
    have ha : a ≤ 1 := hw.1
    have ht : ¬Binary t := fun h => hf (by simp [Binary,ha] at h ⊢; exact h)
    cases t with
    | nil => exact False.elim (ht (by simp [Binary]))
    | cons b t =>
      have hb : b ≤ a+1 := hw.2.1
      by_cases he : b ≤ 1
      · exact (ih ⟨he,hw.2.2⟩ ht).cons a
      · rw [show a=1 by omega, show b=2 by omega]
        exact sublist_append_left [1,2] t

def drops (f : ℕ → ℕ) : ℕ → Word → ℕ
  | _, [] => 0
  | a, b :: w => (if b < a then f b else 0) + drops f b w

def stat (f : ℕ → ℕ) (w : Word) := drops f 0 w
def desc (w : Word) := stat (fun _ => 1) w

theorem stat_lift (f : ℕ → ℕ) (m : ℕ) (u : Word) {v : Word} (hv : Cat v) :
    drops f (m+1) (liftWord u ++ v) =
      drops (fun j => f (j+1)) m u + stat f v + if v=[] then 0 else f 0 := by
  induction u generalizing m with
  | nil =>
    by_cases he : v = []
    · subst v; simp [liftWord,stat,drops]
    obtain ⟨t,rfl⟩ := first_zero hv he
    simp [liftWord,stat,drops, Nat.add_comm]
  | cons x u ih =>
    change (if x+1 < m+1 then f (x+1) else 0) +
      drops f (x+1) (liftWord u ++ v) = _
    rw [ih]
    simp [drops, Nat.add_assoc]

theorem stat_node (f : ℕ → ℕ) (u : Word) {v : Word} (hv : Cat v) :
    stat f (node u v) = stat (fun j => f (j+1)) u + stat f v +
      if u=[] ∨ v=[] then 0 else f 0 := by
  cases u with
  | nil => simp [stat, node, liftWord, drops]
  | cons x u =>
    change 0 + (0 + drops f (x+1) (liftWord u ++ v)) = _
    rw [stat_lift f x u hv]
    simp [stat,drops]

theorem stat_flat (f : ℕ → ℕ) {w : Word} (h : Flat w) : stat f w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    subst x
    simpa [stat,drops] using ih (fun z hz => h z (by simp [hz]))

theorem desc_node (u : Word) {v : Word} (hv : Cat v) :
    desc (node u v) = desc u + desc v + if u=[] ∨ v=[] then 0 else 1 :=
  stat_node (fun _ => 1) u hv

end CatalanReturn
