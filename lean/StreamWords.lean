import StreamRanks
import RowsMachine
import Mathlib.Data.Fintype.Pi

/-! A least word with all prescribed prefix ranks at the reference letters.
Only the number of each letter in a gap matters. -/
noncomputable section
namespace BinomialRows.Stream

open Finset
variable {α : Type*} [LinearOrder α] {z a : α}

abbrev Other (z : α) := {a : α // a ≠ z}

theorem split_at {w : List α} {i : ℕ} (hi : i < w.count z) :
    ∃ u v, w = u ++ z :: v ∧ u.count z = i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    rw [List.count_cons] at hi
    by_cases e : b = z
    · subst b
      cases i with
      | zero => exact ⟨[],w,rfl,rfl⟩
      | succ i =>
        obtain ⟨u,v,rfl,h⟩ := ih (i:=i) (by simpa using hi)
        exact ⟨z::u,v,rfl,by simp [h]⟩
    · obtain ⟨u,v,rfl,h⟩ := ih (i:=i) (by simpa [e] using hi)
      exact ⟨b::u,v,rfl,by simp [e,h]⟩

theorem Follows.join {R : ℕ → ℕ} {w l : List α} (hw : Follows z a R w)
    (hl : Follows z a (fun i => R (w.count z + i) - w.count a) l)
    (he : ∀ i, w.count a ≤ R (w.count z + i)) :
    Follows z a R (w ++ l) := by
  intro u v e
  have tail (b) (h : l = b ++ z :: v) : (w ++ b).count a = R ((w ++ b).count z) := by
    rw [List.count_append,List.count_append,hl b v h]
    exact Nat.add_sub_of_le (he _)
  rcases List.append_eq_append_iff.mp e with ⟨b,rfl,h⟩ | ⟨b,rfl,h⟩
  · exact tail b h
  · cases b with
    | nil => simpa using tail [] (by simpa using h.symm)
    | cons c b =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact hw _ _ rfl

variable [Fintype α]

theorem other_size (z : α) : Fintype.card (Other z) = Fintype.card α - 1 := by
  simp [Other]

theorem count_length (z : α) (w : List α) :
    w.count z + ∑ j : Other z, w.count j.val = w.length := by
  have hh : ∑ a : α, w.count a = w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,ih,List.length_cons]
      simp
  rw [← hh,← Fintype.sum_subtype_add_sum_subtype (fun a => a = z)]
  simp [Other]
  rw [(default : {a : α // a = z}).property]

theorem least_equivalent {k : ℕ} (hk : 1 ≤ k) (w : List α) :
    ∃ v, Equivalent k v w ∧ Least k v := by
  classical
  let s : Finset (List α) :=
    (univ.image (fun x : Fin w.length → α => List.ofFn x)).filter (fun v => Equivalent k v w)
  have mem (v) (e : Equivalent k v w) : v ∈ s := by
    apply mem_filter.mpr
    refine ⟨?_,e⟩
    have h := equiv_length hk e
    suffices aux : ∀ n, v.length = n →
        v ∈ univ.image (fun x : Fin n → α => List.ofFn x) from aux _ h
    rintro _ rfl
    exact mem_image.mpr ⟨v.get,mem_univ _,List.ofFn_get _⟩
  obtain ⟨v,hv,h⟩ := s.exists_min_image id ⟨w,mem _ (fun _ _ => rfl)⟩
  have ev := (mem_filter.mp hv).2
  refine ⟨v,ev,?_⟩
  intro u e hlt
  exact (not_lt_of_ge (h _ (mem _ (fun t ht => (e t ht).trans (ev t ht))))) hlt

private theorem gap (m : Other z → ℕ) :
    ∃ l : List α, l.count z = 0 ∧ ∀ j : Other z, l.count j.val = m j := by
  suffices aux : ∀ s : Finset (Other z), ∃ l : List α, l.count z = 0 ∧
      ∀ j : Other z, l.count j.val = if j ∈ s then m j else 0 by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l,hl,h⟩ := ih
    refine ⟨List.replicate (m a) a.val ++ l,by simp [List.count_replicate,hl,a.property],?_⟩
    intro j
    by_cases e : a = j
    · subst j; simp [h,ha]
    · simp [List.count_replicate,h,show a.val ≠ j.val from mt Subtype.ext e,Ne.symm e]

theorem make_word (R : Other z → ℕ → ℕ) (h0 : ∀ j, R j 0 = 0)
    (hm : ∀ j, Monotone (R j)) (m : ℕ) :
    ∃ w : List α, w.count z = m ∧ (∀ j : Other z, w.count j.val = R j (m-1)) ∧
      ∀ j : Other z, Follows z j.val (R j) w := by
  induction m with
  | zero =>
    refine ⟨[],rfl,fun j => (h0 j).symm,?_⟩
    intro j u v e
    cases u <;> cases e
  | succ m ih =>
    obtain ⟨w,hw,hcount,hf⟩ := ih
    obtain ⟨l,hz,hl⟩ := gap (fun j => R j m - R j (m-1))
    refine ⟨w ++ (l ++ [z]),by simp [hw,hz],?_,?_⟩
    · intro j
      simpa [hcount,hl,Ne.symm j.property] using
        Nat.add_sub_of_le (hm j (show m-1 ≤ m by omega))
    · intro j
      apply (hf j).join
      · intro u v e
        rcases List.append_eq_append_iff.mp e with ⟨b,rfl,h⟩ | ⟨b,rfl,_⟩
        · have e : b = [] := by cases b <;> simp_all
          subst b
          simp [hl,hw,hz,hcount]
        · cases b with
          | nil =>
            simp only [List.append_nil] at hz hl
            simpa [hw,hcount,hz] using hl j
          | cons c b =>
            simp_all
      · intro i
        rw [hcount,hw]
        exact hm _ (by omega)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.Other
#print axioms BinomialRows.Stream.split_at
#print axioms BinomialRows.Stream.Follows.join
#print axioms BinomialRows.Stream.other_size
#print axioms BinomialRows.Stream.count_length
#print axioms BinomialRows.Stream.least_equivalent
#print axioms BinomialRows.Stream.make_word
