import ActionTable

namespace ActionTable
open Classical
variable {I X : Type} {R : Table I X}

private theorem through (hs : sweep R = R) {i a j b} (hab : R i a j b) (k : I) :
    ∃ c, R i a k c ∧ R k c j b :=
  (show sweep R i a j b by rw [hs]; exact hab).2 k

def Part (R : Table I X) (s : Set I) (v : I → X) :=
  ∀ i ∈ s, ∀ j ∈ s, R i (v i) j (v j)

/-- A non-singleton row contains the entire active range. Thus any common
    extension is forced by a singleton row or can use any active value. -/
private theorem choose_next (hr : Regular R) (hs : sweep R = R) {s : Set I}
    (hne : s.Nonempty) {v : I → X} (hv : Part R s v) (k : I) :
    ∃ b, R k b k b ∧ ∀ i ∈ s, R i (v i) k b := by
  obtain ⟨p,hp⟩ := hne
  by_cases hf : ∃ i ∈ s, ∃ b, ∀ c, R i (v i) k c → c = b
  · obtain ⟨i,hi,b,hb⟩ := hf
    have hall : ∀ j ∈ s, R j (v j) k b := by
      intro j hj
      obtain ⟨d,e,f⟩ := through hs (hv i hi j hj) k
      rw [← hb d e]
      exact hr.1 _ _ _ _ f
    obtain ⟨x,e,f⟩ := through hs (hall i hi) k
    exact ⟨b, hb x e ▸ f, hall⟩
  · obtain ⟨b,e,_⟩ := through hs (hv p hp p hp) k
    obtain ⟨c,_,fcc⟩ := through hs e k
    have eb := hr.2.1 k c b fcc
    subst c
    refine ⟨b,fcc,?_⟩
    intro i hi
    obtain ⟨a,_,ha⟩ := through hs e i
    obtain ⟨d,hd,_⟩ := through hs (hv i hi i hi) k
    have aux : ∃ f, R i (v i) k f ∧ f ≠ d := by
      by_contra bad
      exact hf ⟨i,hi,d,fun f h => by_contra (fun hn => bad ⟨f,h,hn⟩)⟩
    obtain ⟨f,hf',hne'⟩ := aux
    simpa [vote,Ne.symm hne'] using hr.2.2 i k ha hd hf'

theorem extend (hr : Regular R) (hs : sweep R = R) {s : Set I}
    (hne : s.Nonempty) {v : I → X} (hv : Part R s v) (t : Finset I) :
    ∃ w, (∀ i ∈ s, w i = v i) ∧ Part R (s ∪ (t : Set I)) w := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨v,fun _ _ => rfl,by simpa using hv⟩
  | @insert k t _ ih =>
    obtain ⟨w,he,hw⟩ := ih
    let u := s ∪ (t : Set I)
    rw [Finset.coe_insert, Set.union_insert]
    by_cases hk : k ∈ u
    · exact ⟨w, he, by rw [Set.insert_eq_of_mem hk]; exact hw⟩
    obtain ⟨b,hbb,hb⟩ := choose_next hr hs (hne.mono Set.subset_union_left) hw k
    let w' := fun i => if i = k then b else w i
    have keep : ∀ i ∈ u, w' i = w i := fun i hi =>
      ite_eq_right (show i ≠ k from fun h => hk (h ▸ hi))
    have val : w' k = b := ite_eq_left rfl
    refine ⟨w',fun i hi => (keep i (.inl hi)).trans (he i hi),?_⟩
    intro i hi j hj
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · rw [val]; exact hbb
    · rw [val,keep j hj]; exact hr.1 _ _ _ _ (hb j hj)
    · rw [val,keep i hi]; exact hb i hi
    · rw [keep i hi, keep j hj]; exact hw i hi j hj

theorem support [Finite I] [Finite X] {R : Table I X} (hr : Regular R) (i : I) (a : X)
    (j : I) (b : X) :
    normalize R i a j b ↔ ∃ v, Fits R v ∧ v i = a ∧ v j = b := by
  classical
  constructor
  · intro h
    have hn := regular_normalize hr
    have hs := stable R
    let v := fun k => if k = i then a else b
    have vi : v i = a := ite_eq_left rfl
    have vj : v j = b := by
      by_cases e : j = i
      · subst j
        exact vi.trans (hn.2.1 i a b h)
      · exact ite_eq_right e
    have self : ∀ {p x q y}, normalize R p x q y → normalize R p x p x := by
      intro p x q y hz
      obtain ⟨z,e,_⟩ := through hs hz p
      rw [hn.2.1 _ _ _ e] at *
      exact e
    have hp : Part (normalize R) {i,j} v := by
      intro p hp q hq
      have h' := hn.1 _ _ _ _ h
      rcases hp with rfl|hp <;> rcases hq with rfl|hq
      · rw [vi]; exact self h
      · rw [Set.mem_singleton_iff.mp hq,vi,vj]; exact h
      · rw [Set.mem_singleton_iff.mp hp,vj,vi]; exact h'
      · rw [Set.mem_singleton_iff.mp hp,Set.mem_singleton_iff.mp hq,vj]; exact self h'
    let := Fintype.ofFinite I
    obtain ⟨w,hw,hd⟩ := extend hn hs (Set.insert_nonempty i {j}) hp Finset.univ
    refine ⟨w, fits_normalize.mp ?_, (hw i (by simp)).trans vi, (hw j (by simp)).trans vj⟩
    exact fun x y => hd x (by simp) y (by simp)
  · rintro ⟨v,h,rfl,rfl⟩
    exact (fits_normalize.mpr h) i j

end ActionTable

#print axioms ActionTable.extend
#print axioms ActionTable.support
