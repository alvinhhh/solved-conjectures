import ThetaIntervals
import Mathlib.Logic.Function.Basic

/-! Cuts of a finite word, read as intervals in its reversal. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {i x : ℕ}

/-- Reverse and relabel the suffix after a cut, then append the prefix. -/
def Out (τ : α → α) (w : List α) (i : ℕ) : List α :=
  ((w.drop i).reverse.map τ) ++ w.take i

/-- The word obtained from the cut is fixed by reversal and relabelling. -/
def Success (τ : α → α) (w : List α) (i : ℕ) : Prop :=
  i ≤ w.length ∧ (Out τ w i).reverse.map τ = Out τ w i

private theorem letter [Inhabited α] {v : List α}
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!) (hx : x < v.length) :
    v[x]? = some (w (v.length - 1 - x)) := by
  have hr : v.length - 1 - x < v.reverse.length := by
    rw [List.length_reverse]; omega
  have he : v.length - 1 - (v.length - 1 - x) = x := by omega
  rw [hw _ (by omega), getElem!_pos v.reverse _ hr, ← List.getElem?_eq_getElem hr,
    List.getElem?_reverse (by omega), he]

private theorem out_length {v : List α} (hi : i ≤ v.length) :
    (Out τ v i).length = v.length := by
  simp only [Out, List.length_append, List.length_map, List.length_reverse,
    List.length_drop, List.length_take]
  omega

private theorem out_left [Inhabited α] {v : List α}
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!) (hx : x < v.length - i) :
    (Out τ v i)[x]? = some (τ (w x)) := by
  have hl : x < ((v.drop i).reverse.map τ).length := by
    simp only [List.length_map, List.length_reverse, List.length_drop]; exact hx
  have hd : x < (v.drop i).length := by rw [List.length_drop]; exact hx
  have he : v.length - 1 - (i + (v.length - i - 1 - x)) = x := by omega
  rw [Out, List.getElem?_append_left hl, List.getElem?_map, List.getElem?_reverse hd,
    List.getElem?_drop, List.length_drop, letter hw (by omega), he, Option.map_some]

private theorem out_right [Inhabited α] {v : List α}
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!) (hi : i ≤ v.length)
    (hl : v.length - i ≤ x) (hx : x < v.length) :
    (Out τ v i)[x]? = some (w (v.length - 1 - x + (v.length - i))) := by
  have hn : ((v.drop i).reverse.map τ).length = v.length - i := by
    simp only [List.length_map, List.length_reverse, List.length_drop]
  have he : v.length - 1 - (x - (v.length - i)) =
      v.length - 1 - x + (v.length - i) := by omega
  rw [Out, List.getElem?_append_right (by omega), hn,
    List.getElem?_take_of_lt (by omega), letter hw (by omega), he]

private theorem fixed_letter {v : List α} (hi : Success τ v i) (hx : x < v.length) :
    (Out τ v i)[x]? = ((Out τ v i)[v.length - 1 - x]?).map τ := by
  have hn : (Out τ v i).length = v.length := out_length hi.1
  have h := congrArg (fun u : List α => u[x]?) hi.2
  simp only [List.getElem?_map] at h
  rw [List.getElem?_reverse (by omega), hn] at h
  exact h.symm

/-- The initial shift forced by a successful cut. -/
private theorem cut_shift [Inhabited α] {v : List α} (ht : Function.Involutive τ)
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!)
    (hi : Success τ v i) (hx : x < v.length - i) (hx' : x < i) :
    w x = w (x + (v.length - i)) := by
  have hn := hi.1
  have he : v.length - 1 - (v.length - 1 - x) = x := by omega
  have h := fixed_letter hi (show x < v.length by omega)
  rw [out_left hw hx, out_right hw hn (by omega) (by omega), he, Option.map_some] at h
  exact ht.injective (Option.some.inj h)

/-- A cut in the second half gives a square prefix and a fixed tail. -/
theorem cut_to_rep [Inhabited α] {v : List α} (ht : Function.Involutive τ)
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!)
    (hi : Success τ v i) (hb : v.length ≤ 2 * i) (hi' : i < v.length) :
    Rep τ w v.length (v.length - i) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x _ hx
    exact cut_shift ht hw hi (by omega) (by omega)
  · intro y hy hyn
    have h := fixed_letter hi (show v.length - 1 - y + (v.length - i) < v.length by omega)
    rw [out_right hw hi.1 (by omega) (by omega),
      out_right hw hi.1 (by omega) (by omega), Option.map_some] at h
    have h' := Option.some.inj h
    have e₁ : v.length - 1 - (v.length - 1 - y + (v.length - i)) + (v.length - i) = y := by
      omega
    have e₂ : v.length - 1 - (v.length - 1 - (v.length - 1 - y + (v.length - i))) +
        (v.length - i) = v.length - 1 - y + 2 * (v.length - i) := by omega
    rw [e₁, e₂] at h'
    exact h'

/-- A cut in the first half gives a common border and a fixed center. -/
theorem cut_to_middle [Inhabited α] {v : List α} (ht : Function.Involutive τ)
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!)
    (hi : Success τ v i) (hb : 2 * i ≤ v.length) : Middle τ w v.length i := by
  refine ⟨hb, ?_, ?_⟩
  · intro x _ hx
    exact cut_shift ht hw hi (by omega) (by omega)
  · intro x hl hr
    have h := fixed_letter hi (show x < v.length by omega)
    rw [out_left hw hr, out_left hw (by omega), Option.map_some] at h
    have h' := ht.injective (Option.some.inj h)
    have e : v.length - i - 1 - x + i = v.length - 1 - x := by omega
    rw [e]
    exact h'

/-- The reversal is fixed on its full interval exactly when the word is fixed. -/
theorem reverse_mirror [Inhabited α] {v : List α} (ht : Function.Involutive τ)
    (hw : ∀ i : ℕ, i < v.length → w i = v.reverse[i]!) :
    Mirror τ w 0 v.length ↔ v.reverse.map τ = v := by
  have hl : ∀ x : ℕ, x < v.length → (v.reverse.map τ)[x]? = some (τ (w x)) := by
    intro x hx
    have e : v.length - 1 - (v.length - 1 - x) = x := by omega
    rw [List.getElem?_map, List.getElem?_reverse hx, letter hw (by omega), e,
      Option.map_some]
  constructor
  · intro h
    apply List.ext_getElem?
    intro x
    by_cases hx : x < v.length
    · rw [hl x hx, letter hw hx, h x (Nat.zero_le x) hx, ht, Nat.add_zero]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hx),
        List.getElem?_eq_none (Nat.le_of_not_lt hx)]
  · intro h x _ hx
    have h' := hl x hx
    rw [h, letter hw hx] at h'
    rw [Nat.add_zero, Option.some.inj h', ht]

end ThetaWords

#print axioms ThetaWords.Out
#print axioms ThetaWords.Success
#print axioms ThetaWords.cut_to_rep
#print axioms ThetaWords.cut_to_middle
#print axioms ThetaWords.reverse_mirror
