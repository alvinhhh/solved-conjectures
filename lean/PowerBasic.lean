import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.OfFn

/-! Distinct contiguous factors in a finite prefix. Positions start at zero. -/
namespace RationalPower

variable {α : Type*}

def block (w : ℕ → α) (s l : ℕ) : List α :=
  List.ofFn fun i : Fin l => w (s+i.val)

@[simp] theorem block_length (w : ℕ → α) (s l : ℕ) :
    (block w s l).length = l := by simp [block]

theorem block_letter (w : ℕ → α) (s l i : ℕ) (hi : i < l) :
    (block w s l)[i]? = some (w (s+i)) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [block]

theorem block_agree (x y : ℕ → α) (i j k : ℕ) :
    block x i k = block y j k ↔ ∀ d < k, x (i+d) = y (j+d) := by
  constructor
  · intro he d hd
    have h := congrArg (fun w : List α => w[d]?) he
    simpa only [block_letter x i k d hd, block_letter y j k d hd, Option.some.injEq] using h
  · intro he
    apply List.ext_getElem (by simp)
    intro d hd _
    rw [block_length] at hd
    simpa [block] using he d hd

def HasPeriod (v : List α) (p : ℕ) : Prop :=
  ∀ i, i+p < v.length → v[i]? = v[i+p]?

def Admits (v : List α) (p : ℕ) : Prop :=
  0 < p ∧ 2*p ≤ v.length ∧ HasPeriod v p

theorem period_block (x : ℕ → α) (s l p : ℕ) :
    HasPeriod (block x s l) p ↔ ∀ i, i+p < l → x (s+i) = x (s+i+p) := by
  unfold HasPeriod
  rw [block_length]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [block_letter x s l i (by omega), block_letter x s l (i+p) hi, Nat.add_assoc,
    Option.some.injEq]

variable [DecidableEq α]

def Fac (w : ℕ → α) (n j : ℕ) : Finset (List α) :=
  (Finset.range (n+1-j)).image (fun i => block w i j)

def factors (w : ℕ → α) (n : ℕ) : Finset (List α) :=
  (Finset.range (n+1)).biUnion (Fac w n)

theorem mem_fac (w : ℕ → α) (n j : ℕ) (v : List α) :
    v ∈ Fac w n j ↔ ∃ i, i+j ≤ n ∧ block w i j = v := by
  simp only [Fac, Finset.mem_image, Finset.mem_range]
  apply exists_congr
  intro i
  exact and_congr_left' (by omega)

theorem mem_factors (w : ℕ → α) (n : ℕ) (v : List α) :
    v ∈ factors w n ↔ ∃ i, i+v.length ≤ n ∧ block w i v.length = v := by
  simp only [factors, Finset.mem_biUnion, Finset.mem_range, mem_fac]
  constructor
  · rintro ⟨j,_,i,hi,rfl⟩
    rw [block_length]
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨v.length, by omega, i, hi, he⟩

noncomputable def below (w : ℕ → α) (n b : ℕ) : Finset (List α) := by
  classical
  exact (factors w n).filter (fun v => ∃ p < b, Admits v p)

theorem mem_below (w : ℕ → α) (n b : ℕ) (v : List α) :
    v ∈ below w n b ↔ v ∈ factors w n ∧ ∃ p < b, Admits v p := by
  classical
  exact Finset.mem_filter

/-- Distinct nonempty factors with a period at most half their length. -/
noncomputable def rp (w : ℕ → α) (n : ℕ) := (below w n (n+1)).card

end RationalPower
