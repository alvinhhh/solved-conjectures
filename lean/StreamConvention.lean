import StreamRows

/-! A different prefix cutoff and deletion of the empty word give
a simple shift of the original row count away from the endpoints. -/
noncomputable section
namespace BinomialRows.Stream

variable {α : Type*} [LinearOrder α] {k H t : ℕ}

def positiveRow (k H t : ℕ) (v : List α) : Set (List α) :=
  {z | z.length ≤ H-t ∧ v ++ z ≠ [] ∧ Least k (v ++ z)}

def shorterRows (α : Type*) [LinearOrder α] (k H t : ℕ) :=
  (positiveRow k H t '' {v : List α | v.length < t}).ncard

theorem shorter_one (α : Type*) [LinearOrder α] (k H : ℕ) :
    shorterRows α k H 1 = 1 := by
  have e : {v : List α | v.length < 1} = {[]} := by
    ext v
    change v.length < 1 ↔ v = []
    cases v <;> simp
  rw [shorterRows,e,Set.image_singleton,Set.ncard_singleton]

variable [Fintype α] [Nonempty α]

private theorem finite_prefixes (α : Type*) [Fintype α] (n : ℕ) :
    ({a : List α | a.length ≤ n} : Set (List α)).Finite := by
  let f : (Σ m : Fin (n+1), Fin m.val → α) → List α := fun s => List.ofFn s.2
  refine (Set.finite_range f).subset ?_
  intro a ha
  exact ⟨⟨⟨a.length, Nat.lt_succ_of_le ha⟩,a.get⟩,List.ofFn_get a⟩

theorem shorter_shift (α : Type*) [LinearOrder α] [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hh : t < H) :
    shorterRows α k H t = 1 + rowCount α k (H-1) (t-1) := by
  let a : α := Finset.univ.min' Finset.univ_nonempty
  have ha (b : α) : a ≤ b := Finset.min'_le _ _ (Finset.mem_univ _)
  have hnil : Least k ([] : List α) := by
    intro w he
    have e := equiv_length hk he
    rw [List.length_nil,List.length_eq_zero_iff] at e
    rw [e]
    exact lt_irrefl ([] : List α)
  let E := positiveRow (α:=α) k H t []
  let T := residual k (H-1) (t-1) '' {v : List α | v.length ≤ t-1}
  have hsub : H-1-(t-1) = H-t := by omega
  have fresh : E ∉ T := by
    rintro ⟨v,_,he⟩
    have hp : [a] ∈ E :=
      ⟨show 1 ≤ H-t by omega,by simp,(least_cons hk ha []).mpr hnil⟩
    rw [← he] at hp
    have hv := least_prefix hk v [a] hp.2
    have hn : [] ∈ residual k (H-1) (t-1) v :=
      ⟨Nat.zero_le _,by simpa using hv⟩
    rw [he] at hn
    exact hn.2.1 rfl
  have same (v : List α) (hv : v ≠ []) :
      positiveRow k H t v = residual k (H-1) (t-1) v := by
    ext z
    simp only [positiveRow,residual,Set.mem_ofPred_eq,hsub]
    have hw : v ++ z ≠ [] := fun h => hv (List.append_eq_nil_iff.mp h).1
    exact and_congr_right fun _ => and_iff_right hw
  have eq : positiveRow k H t '' {v : List α | v.length < t} = insert E T := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      change v.length < t at hv
      by_cases he : v = []
      · subst v
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem E ⟨v,show v.length ≤ t-1 by omega,(same v he).symm⟩
    · rintro (rfl|⟨v,hv,rfl⟩)
      · exact ⟨[],show 0 < t by omega,rfl⟩
      · change v.length ≤ t-1 at hv
        by_cases he : v = []
        · subst v
          refine ⟨[a],show 1 < t by omega,?_⟩
          rw [same [a] (by simp)]
          ext z
          exact and_congr_right fun _ => least_cons hk ha z
        · exact ⟨v,show v.length < t by omega,same v he⟩
  rw [shorterRows,eq,Set.ncard_insert_of_notMem fresh
    ((finite_prefixes α (t-1)).image _),Nat.add_comm]
  rfl

end BinomialRows.Stream

#print axioms BinomialRows.Stream.positiveRow
#print axioms BinomialRows.Stream.shorterRows
#print axioms BinomialRows.Stream.shorter_one
#print axioms BinomialRows.Stream.shorter_shift
