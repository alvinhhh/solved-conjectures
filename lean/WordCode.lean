import WordDefs
import Mathlib.Tactic.Ring

namespace WordsLower
open List

def bs (T i : ℕ) : List Bool := replicate (i*T) false
def asRun (T : ℕ) : List Bool := replicate T true

@[simp] theorem bs_zero (T : ℕ) : bs T 0 = [] := by simp [bs]
theorem bs_add (T i j : ℕ) : bs T (i+j) = bs T i ++ bs T j := by
  simp only [bs, Nat.add_mul, replicate_add]

def code (d T : ℕ) (i : Fin (d+1)) : List Bool :=
  if i.val = 0 then [true] else if i.val = d then bs T d
  else bs T i.val ++ asRun T ++ bs T (d-i.val)

theorem code_nonempty {d T : ℕ} (hd : 0 < d) (ht : 0 < T) (a : Fin (d+1)) :
    code d T a ≠ [] := by
  have h := Nat.mul_pos hd ht
  simp [code, bs, asRun]
  split_ifs <;> simp [hd.ne', ht.ne']

private theorem sep {d T : ℕ} (ht : 0 < T) (a b : Fin (d+1)) (hab : a.val < b.val)
    (u v : List Bool) : code d T a ++ u ≠ code d T b ++ v := by
  have hi := Nat.mul_lt_mul_of_pos_right hab ht
  have left : (code d T a ++ u)[a.val*T]? = some true := by
    unfold code
    split
    · rename_i he; simp [he]
    · rw [ite_eq_right (by omega), append_assoc, append_assoc, getElem?_append_right (by simp [bs])]
      simp [bs, asRun, ht]
  have right : (code d T b ++ v)[a.val*T]? = some false := by
    unfold code
    rw [ite_eq_right (by omega)]
    split
    · rename_i he
      rw [he] at hi
      rw [getElem?_append_left (by simpa [bs])]
      simp [bs, hi]
    · rw [append_assoc, append_assoc, getElem?_append_left (by simpa [bs])]
      simp [bs, hi]
  intro h
  rw [h, right] at left
  contradiction

def mirror (d : ℕ) (i : Fin (d+1)) : Fin (d+1) :=
  if i.val = 0 ∨ i.val = d then i else ⟨d-i.val, by omega⟩

theorem mirror_twice (d : ℕ) (i : Fin (d+1)) : mirror d (mirror d i) = i := by
  by_cases e : i.val = 0 ∨ i.val = d
  · simp only [mirror, ite_eq_left e]
  have f : ¬ (d-i.val = 0 ∨ d-i.val = d) := by omega
  apply Fin.ext
  simp only [mirror, ite_eq_right e, ite_eq_right f]
  omega

theorem code_reverse (d T : ℕ) (i : Fin (d+1)) :
    (code d T i).reverse = code d T (mirror d i) := by
  by_cases e : i.val = 0
  · simp only [mirror, e, true_or, ite_true, code, reverse_singleton]
  by_cases f : i.val = d
  · simp only [mirror, f, or_true, ite_true]
    simp [code, bs, f]
    split <;> simp
  have g : d-i.val ≠ 0 := by omega
  have j : d-i.val ≠ d := by omega
  have l : d-(d-i.val) = i.val := by omega
  simp only [mirror, not_or.mpr ⟨e,f⟩, ite_false, code, ite_eq_right e, ite_eq_right f,
    ite_eq_right g, ite_eq_right j, l]
  simp [bs, asRun]

theorem code_bifix {d T : ℕ} (ht : 0 < T) : Bifix (code d T) := by
  have h : ∀ a b u v, code d T a ++ u = code d T b ++ v → a = b := by
    intro a b u v e
    rcases Nat.lt_trichotomy a.val b.val with l|l|l
    · exact (sep ht a b l u v e).elim
    · exact Fin.ext l
    · exact (sep ht b a l v u e.symm).elim
  refine ⟨h, ?_⟩
  intro a b u v e
  have hr := congrArg List.reverse e
  simp only [reverse_append, code_reverse] at hr
  simpa only [mirror_twice] using congrArg (mirror d) (h _ _ _ _ hr)

theorem code_inj {d T : ℕ} (hd : 0 < d) (ht : 0 < T) :
    Function.Injective (List.flatMap (code d T)) := by
  intro a
  induction a with
  | nil =>
    intro b e
    cases b with
    | nil => rfl
    | cons i b => simp [code_nonempty hd ht i] at e
  | cons i a ih =>
    intro b e
    cases b with
    | nil => simp [code_nonempty hd ht i] at e
    | cons j b =>
      simp only [flatMap_cons] at e
      obtain rfl := (code_bifix ht).1 _ _ _ _ e
      rw [ih (append_cancel_left e)]

end WordsLower
