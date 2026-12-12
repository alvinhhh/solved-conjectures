import WordStages
import WordStream
import WordLabels

namespace WordsLower
open List

def width (T i : ℕ) := if i = 0 then T+1 else 1
def gaps (M b n : ℕ) := (range n).map fun k => b + label M k
def mark {d : ℕ} (w : ℕ → Fin (d+1)) (q : ℕ) := w (q-1) = z d ∧ w q ≠ z d

structure Grid {d : ℕ} (w : ℕ → Fin (d+1)) (T M i b n : ℕ) (f : ℕ → ℕ) : Prop where
  step : ∀ k < n, f (k+1) = f k + (width T i + b + label M k)
  head : ∀ k < n, (w (f k)).val = i
  nonz : ∀ k < n, w (f k) ≠ z d
  last : ∀ k < n, w (f (k+1)-1) = z d
  inside : ∀ k < n, ∀ q, f k < q → q < f (k+1) → ¬mark w q

private theorem cell_mark {d T i N s : ℕ} {w : ℕ → Fin (d+1)}
    (ht : 0 < T) (hi : i < d) (hn : 0 < N) (h : At w s (cell d T i N)) :
    (w s).val = i ∧ w s ≠ z d ∧ w (s+(width T i+N)-1) = z d ∧
    ∀ q, s < q → q < s+(width T i+N) → ¬mark w q := by
  let B := if i = 0 then T else 1
  let R := if i = 0 then N+1 else N
  let a : Fin (d+1) := ⟨i, by omega⟩
  have hp : 0 < B ∧ 0 < R ∧ B+R = width T i + N := by
    unfold B R width; split <;> omega
  have e : cell d T i N = replicate B a ++ replicate R (z d) := by
    unfold cell B R a
    split
    · rename_i h; subst i
      simp [replicate_succ, append_assoc]
    · simp [Nat.min_eq_left hi.le]
  rw [e] at h
  have x : ∀ q, s ≤ q → q < s+B → w q = a := by
    intro q l r
    have t := h.split.1 (q-s) (by simp; omega)
    rw [getElem?_replicate, ite_eq_left (by omega), show s+(q-s)=q by omega] at t
    exact (Option.some.inj t).symm
  have y : ∀ q, s+B ≤ q → q < s+B+R → w q = z d := by
    intro q l r
    have t := h.split.2 (q-(s+B)) (by simp; omega)
    rw [length_replicate, getElem?_replicate, ite_eq_left (by omega),
      show s+B+(q-(s+B))=q by omega] at t
    exact (Option.some.inj t).symm
  have ne : a ≠ z d := by intro e; have : i=d := congrArg Fin.val e; omega
  refine ⟨by rw [x s le_rfl (by omega)], by rwa [x s le_rfl (by omega)],
    y _ (by omega) (by omega), ?_⟩
  intro q l r m
  by_cases hq : q < s+B
  · exact ne ((x (q-1) (by omega) (by omega)).symm.trans m.1)
  · exact m.2 (y q (by omega) (by omega))

@[simp] theorem cell_length (d T i N : ℕ) :
    (cell d T i N).length = width T i + N := by
  unfold cell width; split <;> simp <;> omega

theorem grid_of_chunk {d T M i b n s : ℕ} {w : ℕ → Fin (d+1)}
    (ht : 0 < T) (hi : i < d) (hb : 0 < b)
    (h : At w s (chunk d T i (gaps M b n))) :
    ∃ f, f 0 = s ∧ f n = s+(chunk d T i (gaps M b n)).length ∧ Grid w T M i b n f := by
  let L := fun k => chunk d T i (gaps M b k)
  let f := fun k => s+(L k).length
  have app (k : ℕ) : L (k+1) = L k ++ cell d T i (b+label M k) := by
    simp [L, chunk, gaps, range_succ]
  have pre : ∀ k ≤ n, At w s (L k) := by
    intro k hk
    change At w s (L n) at h
    induction hk with
    | refl => exact h
    | step _ ih =>
      rw [app] at h
      exact ih h.split.1
  have act (k : ℕ) (hk : k < n) : At w (f k) (cell d T i (b+label M k)) := by
    have v := pre _ hk
    rw [app] at v
    exact v.split.2
  have step (k : ℕ) (_ : k < n) : f (k+1) = f k+(width T i+b+label M k) := by
    unfold f; rw [app,length_append,cell_length]; omega
  have info := fun k hk => cell_mark ht hi (show 0 < b+label M k by omega) (act k hk)
  refine ⟨f, by simp [f,L,chunk,gaps],rfl,step,fun k hk => (info k hk).1,
    fun k hk => (info k hk).2.1, ?_, ?_⟩
  · intro k hk
    rw [step k hk, Nat.add_assoc (width T i)]
    exact (info k hk).2.2.1
  · intro k hk q l r
    rw [step k hk, Nat.add_assoc (width T i)] at r
    exact (info k hk).2.2.2 q l r

end WordsLower
