import CatalanCode

/-! Run lengths recorded in order, separately for each letter. We store
the number of extra copies so that even a zero entry emits a letter. -/
namespace CatalanReturn
open List

abbrev Bundle := ℕ → List ℕ

def putRun (b : Bundle) (a d : ℕ) : Bundle :=
  fun i => if i = a then d :: b i else b i

def popRun (b : Bundle) (a : ℕ) : Bundle :=
  fun i => if i = a then (b i).tail else b i

theorem pop_put (b : Bundle) (a d : ℕ) : popRun (putRun b a d) a = b := by
  funext i
  by_cases h : i = a <;> simp [putRun,popRun,h]

theorem put_pop (b : Bundle) (a : ℕ) (hn : b a ≠ []) :
    putRun (popRun b a) a ((b a).headD 0) = b := by
  funext i
  by_cases h : i = a
  · subst i
    simp only [putRun, popRun, ite_true]
    cases he : b a with
    | nil => exact False.elim (hn he)
    | cons d t => rfl
  · simp [putRun,popRun,h]

def block (a d : ℕ) (v : Word) : Word := replicate d a ++ a::v

theorem block_succ (a d : ℕ) (v : Word) : block a (d+1) v = a :: block a d v := by
  rw [block, replicate_succ, cons_append,block]

theorem block_head (a d : ℕ) (v : Word) : ∃ t, block a d v = a::t := by
  cases d <;> exact ⟨_,rfl⟩

def expand : Word → Bundle → Word
  | [], _ => []
  | a::w, b => block a ((b a).headD 0) (expand w (popRun b a))

def addRun (a : ℕ) (z : Word × Bundle) : Word × Bundle :=
  if z.1.head? = some a then
    (z.1, putRun (popRun z.2 a) a ((z.2 a).headD 0 + 1))
  else (a::z.1, putRun z.2 a 0)

def parseRuns : Word → Word × Bundle
  | [] => ([], fun _ => [])
  | a::v => addRun a (parseRuns v)

inductive Runs : Word → Bundle → Word → Prop where
  | nil : Runs [] (fun _ => []) []
  | cons (a d : ℕ) {w v : Word} {b : Bundle} (h : Runs w b v) (hr : Red (a::w)) :
      Runs (a::w) (putRun b a d) (block a d v)

theorem runs_exist (v : Word) : ∃ w b, Runs w b v := by
  induction v with
  | nil => exact ⟨_,_,Runs.nil⟩
  | cons a v ih =>
    obtain ⟨w,b,h⟩ := ih
    cases h with
    | nil => exact ⟨_,_,Runs.cons a 0 Runs.nil (isChain_singleton _)⟩
    | cons x d ht hr =>
      by_cases he : a=x
      · subst x
        rw [← block_succ]
        exact ⟨_,_,Runs.cons a (d+1) ht hr⟩
      · exact ⟨_,_,Runs.cons a 0 (Runs.cons x d ht hr) ((red_cons _ _ _).mpr ⟨he,hr⟩)⟩

variable {w v : Word} {b : Bundle}

theorem Runs.red (h : Runs w b v) : Red w := by
  cases h with
  | nil => exact red_nil
  | cons _ _ _ hr => exact hr

theorem Runs.isEmpty (h : Runs w b v) : w = [] ↔ v = [] := by
  cases h with
  | nil => rfl
  | @cons a d w v b _ _ =>
    obtain ⟨t,ht⟩ := block_head a d v
    simp [ht]

theorem Runs.parsed (h : Runs w b v) : parseRuns v = (w,b) := by
  induction h with
  | nil => rfl
  | @cons a d w v b ht hr ih =>
    induction d with
    | zero =>
      have he : w.head? ≠ some a := by
        cases w with
        | nil => simp
        | cons x t =>
          have hx := ((red_cons _ _ _).mp hr).1
          simp [Ne.symm hx]
      change parseRuns (a::v) = _
      rw [parseRuns, ih, addRun]
      exact ite_eq_right he
    | succ d hd =>
      rw [block_succ, parseRuns, hd, addRun]
      simp only [head?_cons, ite_true, pop_put]
      have ha : putRun b a d a = d :: b a := by simp [putRun]
      rw [ha]
      rfl

theorem runs_parse (v : Word) : Runs (parseRuns v).1 (parseRuns v).2 v := by
  obtain ⟨w,b,h⟩ := runs_exist v
  rw [h.parsed]
  exact h

theorem Runs.expanded (h : Runs w b v) : expand w b = v := by
  induction h with
  | nil => rfl
  | @cons a d w v b ht hr ih =>
    rw [expand,pop_put,ih]
    have ha : putRun b a d a = d :: b a := by simp [putRun]
    rw [ha]
    rfl

def Sized (w : Word) (b : Bundle) : Prop := ∀ i, (b i).length = w.count i

theorem Runs.sized (h : Runs w b v) : Sized w b := by
  induction h with
  | nil => intro i; simp
  | cons a d ht hr ih =>
    intro i
    by_cases he : i = a
    · subst i; simp [putRun,ih a]
    · simp [putRun,he,count_cons_of_ne (Ne.symm he),ih i]

theorem runs_expand (hr : Red w) (hs : Sized w b) : Runs w b (expand w b) := by
  induction w generalizing b with
  | nil =>
    have hb : b = fun _ => [] := by
      funext i
      exact length_eq_zero_iff.mp (by simpa using hs i)
    subst b
    exact Runs.nil
  | cons a w ih =>
    have hn : b a ≠ [] := by
      have ha := hs a
      rw [count_cons_self] at ha
      intro he
      rw [he,length_nil] at ha
      omega
    have ht : Red w := by
      cases w with
      | nil => exact red_nil
      | cons x t => exact ((red_cons _ _ _).mp hr).2
    have hp : Sized w (popRun b a) := by
      intro i
      by_cases he : i = a
      · subst i; simp [popRun,hs a]
      · simpa [popRun, he, count_cons_of_ne (Ne.symm he)] using hs i
    have hx := Runs.cons a ((b a).headD 0) (ih ht hp) hr
    rw [put_pop b a hn] at hx
    exact hx

theorem count_block (a d i : ℕ) (v : Word) :
    (block a d v).count i = v.count i + if i=a then d+1 else 0 := by
  induction d with
  | zero =>
    change count i (a::v) = _
    by_cases h : i=a
    · subst i; simp
    · simp [h,count_cons_of_ne (Ne.symm h)]
  | succ d ih =>
    rw [block_succ]
    by_cases h : i=a
    · subst i; simp [ih,Nat.add_assoc]
    · simp [h,count_cons_of_ne (Ne.symm h),ih]

theorem Runs.count (h : Runs w b v) (i : ℕ) :
    v.count i = w.count i + (b i).sum := by
  induction h with
  | nil => simp
  | @cons a d w v b ht hr ih =>
    rw [count_block,ih]
    by_cases he : i=a
    · subst i; simp [putRun]; omega
    · simp [putRun,he,count_cons_of_ne (Ne.symm he)]

theorem mass_count (i : ℕ) (w : Word) :
    mass (fun j => if j=i then 1 else 0) w = w.count i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (if a=i then 1 else 0) + mass _ w = _
    rw [ih]
    by_cases h : a=i
    · subst i; simp [Nat.add_comm]
    · simp [h,count_cons_of_ne h]

theorem read_perm (s t : Bool) (z : LevelCode) : (readCode s z).Perm (readCode t z) := by
  apply perm_iff_count.mpr
  intro i
  rw [← mass_count, ← mass_count, (read_stats s t z).2.1]

end CatalanReturn
