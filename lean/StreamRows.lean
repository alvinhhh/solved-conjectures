import StreamPaths

/-! Residuals for arbitrary languages with small sections. Both length
bounds are inclusive, as in the stated automaticity question. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Weighted
open scoped Classical

variable {α : Type*} (L : List α → Prop)

def row (H t : ℕ) (a : List α) : Set (List α) :=
  {z | z.length ≤ H-t ∧ L (a++z)}

def rowNumber (H t : ℕ) : ℕ :=
  (row L H t '' {a : List α | a.length ≤ t}).ncard

variable [LinearOrder α] [Fintype α] {L} {d γ : ℕ}

omit [LinearOrder α] in
private theorem row_cover (H t : ℕ) (L : List α → Prop) :
    ∃ V : Finset (Set (List α)), V.card = rowNumber L H t ∧
      ∀ a : List α, a.length ≤ t → row L H t a ∈ V := by
  let f : (Σ m : Fin (t+1), Fin m.val → α) → List α := fun w => List.ofFn w.2
  have h : ({a : List α | a.length ≤ t} : Set (List α)).Finite := by
    apply (Set.finite_range f).subset
    intro a ha
    exact ⟨⟨⟨a.length, Nat.lt_succ_of_le ha⟩,a.get⟩,List.ofFn_get a⟩
  refine ⟨(h.image (row L H t)).toFinset,?_,?_⟩
  · rw [rowNumber,Set.ncard_eq_toFinset_card _ (h.image _)]
  · exact fun a ha => (h.image (row L H t)).mem_toFinset.mpr ⟨a,ha,rfl⟩

theorem thin_rows (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d) (H t : ℕ)
    (hn : threshold (Fintype.card α) d ≤ min t (H-t))
    (hL : Thin (d+2) (min t (H-t)) γ L) :
    Lower (Fintype.card α) d γ (min t (H-t)) (rowNumber L H t) := by
  let n := min t (H-t)
  obtain ⟨ι,_,_,ℓ,p,w,f,hs,hu⟩ := samples_exist hq hd hn
  have hp := hs.2.2.2.1
  have hf := hs.2.2.2.2.1
  obtain ⟨V,hV,hcov⟩ := row_cover H t L
  refine lower_of_weighted (continuation hs hL.2 (fun b i => row L H t (p b i))
    (fun _ s z => z ∈ s) ?_ ?_ ?_ ?_)
  · intro b hb
    exact ⟨V,hV.le,fun i => hcov _ ((prefix_len hp (fun j => (hf j).1) b hb.le i).trans
      (min_le_left _ _))⟩
  · exact fun _ _ _ _ _ h => h.2
  · intro b hb i z hz h
    have hbnd : n ≤ H-t := min_le_right _ _
    change (p (b+1) i).length + z.length = n at hz
    rw [hp b hb i,List.length_append] at hz
    refine ⟨by rw [List.length_append]; omega,?_⟩
    rw [← List.append_assoc,← hp b hb i]
    exact h.2
  · intro i
    exact ⟨Nat.zero_le _,by rw [List.append_nil]; exact hL.1 _ (hf i).1 (hu i)⟩

end BinomialRows.Stream

#print axioms BinomialRows.Stream.row
#print axioms BinomialRows.Stream.rowNumber
#print axioms BinomialRows.Stream.thin_rows
