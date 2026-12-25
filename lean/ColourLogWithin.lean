import ColourLogBasic

/-! Bounded-radius reachability inside a finite set. -/
namespace ColourFormal
open Classical
variable {V : Type*} (G : SimpleGraph V)

/-- `Within G H r i v`: there is a walk of length `i` from `r` to `v` inside `H`. -/
inductive Within (H : Finset V) (r : V) : ℕ → V → Prop
  | root : r ∈ H → Within H r 0 r
  | step {i : ℕ} {u v : V} : Within H r i u → v ∈ H → G.Adj u v → Within H r (i + 1) v

variable {G}

theorem Within.mem {H : Finset V} {r v : V} {i : ℕ} (h : Within G H r i v) : v ∈ H := by
  cases h <;> assumption

theorem Within.mono {H H' : Finset V} (hs : H ⊆ H') {r v : V} {i : ℕ} (h : Within G H r i v) :
    Within G H' r i v := by
  induction h with
  | root h => exact .root (hs h)
  | step _ h1 h2 ih => exact .step ih (hs h1) h2

theorem Within.trans {H : Finset V} {r u v : V} {i j : ℕ} (h : Within G H r i u)
    (h' : Within G H u j v) : Within G H r (i + j) v := by
  induction h' with
  | root _ => exact h
  | step _ h1 h2 ih => exact .step ih h1 h2

/-- Breadth-first levels and parents. -/
theorem exists_levels {H : Finset V} {r : V} {h : ℕ}
    (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v) :
    ∃ (δ : V → ℕ) (par : V → V), (∀ v ∈ H, δ v ≤ h) ∧ par r = r ∧
      ∀ v ∈ H, v ≠ r → par v ∈ H ∧ G.Adj v (par v) ∧ δ v = δ (par v) + 1 := by
  let δ : V → ℕ := fun v => if hv : ∃ i, Within G H r i v then Nat.find hv else 0
  have hδle : ∀ v i, Within G H r i v → δ v ≤ i := by
    intro v i hi
    have hv : ∃ i, Within G H r i v := ⟨i, hi⟩
    simp only [δ, hv, dite_true]
    exact Nat.find_min' hv hi
  have hδ : ∀ v ∈ H, Within G H r (δ v) v := by
    intro v hvH
    obtain ⟨i, _, hi⟩ := hH v hvH
    have hv : ∃ i, Within G H r i v := ⟨i, hi⟩
    simp only [δ, hv, dite_true]
    exact Nat.find_spec hv
  have key : ∀ v, ∃ w, (v = r → w = r) ∧
      (v ∈ H → v ≠ r → w ∈ H ∧ G.Adj v w ∧ δ v = δ w + 1) := by
    intro v
    by_cases hvr : v = r
    · exact ⟨r, fun _ => rfl, fun _ h => absurd hvr h⟩
    by_cases hvH : v ∈ H
    · have hw := hδ v hvH
      generalize hj : δ v = j at hw
      cases hw with
      | root _ => exact absurd rfl hvr
      | @step i u _ hu _ huv =>
        refine ⟨u, fun h => absurd h hvr, fun _ _ => ⟨hu.mem, huv.symm, ?_⟩⟩
        have h1 := hδle u i hu
        have h2 := hδle v _ (.step (hδ u hu.mem) hvH huv)
        omega
    · exact ⟨r, fun _ => rfl, fun h => absurd h hvH⟩
  choose par hp1 hp2 using key
  refine ⟨δ, par, ?_, hp1 r rfl, hp2⟩
  intro v hv
  obtain ⟨i, hi, hw⟩ := hH v hv
  exact (hδle v i hw).trans hi

end ColourFormal

#print axioms ColourFormal.Within
#print axioms ColourFormal.Within.mem
#print axioms ColourFormal.Within.mono
#print axioms ColourFormal.Within.trans
#print axioms ColourFormal.exists_levels
