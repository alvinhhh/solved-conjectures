import CatalanExpand

/-! Invariance of the Catalan condition, descents and reduced
subsequences under positive expansion of every letter. -/
namespace CatalanReturn
open List

theorem fits_block (a d m : ℕ) (v : Word) :
    Fits m (block a d v) ↔ a ≤ m ∧ Fits (a+1) v := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [block_succ, Fits, ih]
    simp

theorem drops_block (a d m : ℕ) (v : Word) (f : ℕ → ℕ) :
    drops f m (block a d v) = (if a<m then f a else 0) + drops f a v := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [block_succ,drops,ih]
    simp

variable {w v z : Word} {b : Bundle}

theorem Runs.fits (h : Runs w b v) (m : ℕ) : Fits m v ↔ Fits m w := by
  induction h generalizing m with
  | nil => rfl
  | cons a d ht hr ih => rw [fits_block, ih, Fits]

theorem Runs.cat (h : Runs w b v) : Cat v ↔ Cat w := h.fits 0

theorem Runs.drops_eq (h : Runs w b v) (m : ℕ) (f : ℕ → ℕ) :
    drops f m v = drops f m w := by
  induction h generalizing m with
  | nil => rfl
  | cons a d ht hr ih => rw [drops_block, ih, drops]

theorem Runs.stat_eq (h : Runs w b v) (f : ℕ → ℕ) : stat f v = stat f w :=
  h.drops_eq 0 f

theorem red_tail {a : ℕ} (h : Red (a::z)) : Red z := by
  cases z with
  | nil => exact red_nil
  | cons x z => exact ((red_cons _ _ _).mp h).2

theorem sub_dup (a : ℕ) (t : Word) (hz : Red z) :
    z <+ a::a::t ↔ z <+ a::t := by
  refine ⟨fun h => ?_, fun h => h.cons _⟩
  rcases sublist_cons_iff.mp h with h' | ⟨v,rfl,h'⟩
  · exact h'
  rcases sublist_cons_iff.mp h' with h'' | ⟨v',rfl,_⟩
  · exact h''.cons_cons a
  · exact False.elim (((red_cons _ _ _).mp hz).1 rfl)

theorem sub_block (a d : ℕ) (t : Word) (hz : Red z) :
    z <+ block a d t ↔ z <+ a::t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,he⟩ := block_head a d t
    rw [block_succ,he,sub_dup _ _ hz,← he]
    exact ih

theorem Runs.sub (h : Runs w b v) (hz : Red z) : z <+ v ↔ z <+ w := by
  induction h generalizing z with
  | nil => rfl
  | @cons a d w v b ht hr ih =>
    rw [sub_block _ _ _ hz,sublist_cons_iff,sublist_cons_iff,ih hz]
    refine or_congr Iff.rfl ?_
    apply exists_congr
    intro t
    by_cases he : z = a::t
    · subst z
      rw [ih (red_tail hz)]
    · simp [he]

theorem hit_red {s : Bool} {a c e : ℕ} (h : hit (pattern s) a c e) :
    Red [a,c,e] := by
  rw [red_cons,red_cons]
  have hs : Red [e] := isChain_singleton _
  cases s <;> simp only [pattern,hit] at h <;> exact ⟨by omega, by omega, hs⟩

theorem Runs.avoid (h : Runs w b v) (s : Bool) :
    Avoid (pattern s) v ↔ Avoid (pattern s) w := by
  constructor
  · intro hv a c e he hf
    exact hv a c e ((h.sub (hit_red hf)).mpr he) hf
  · intro hw a c e he hf
    exact hw a c e ((h.sub (hit_red hf)).mp he) hf

theorem Runs.good (h : Runs w b v) {s : Bool} (hc : Cat v) (ha : Avoid (pattern s) v)
    (hn : v ≠ []) : Good s w :=
  ⟨h.cat.mp hc, h.red, (h.avoid s).mp ha, fun e => hn (h.isEmpty.mp e)⟩

theorem Runs.transport {u : Word} (h : Runs w b v) (hr : Red u) (hp : w.Perm u) :
    Runs u b (expand u b) ∧ v.Perm (expand u b) := by
  have hs : Sized u b := by
    intro i
    rw [h.sized i, perm_iff_count.mp hp i]
  have hx := runs_expand hr hs
  refine ⟨hx, perm_iff_count.mpr ?_⟩
  intro i
  rw [h.count i,hx.count i,perm_iff_count.mp hp i]

end CatalanReturn
