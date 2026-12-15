import InnerLocal

namespace InnerLocal
open InnerMatrix
variable {S : Type} [Semigroup S]

/-- The domain cut out by a finite list of elements of S. -/
def common (l : List S) : Set S := {x | ∀ a ∈ l, x ∈ D a}

def zeros (S : Type) [Semigroup S] : Set S := {x | ∀ a : S, x ∈ D a}

def finiteTest (S : Type) [Semigroup S] : Prop := ∃ l : List S, common l = zeros S

def hasZero (S : Type) [Semigroup S] : Prop :=
  ∃ z ∈ inner S, ∀ r ∈ inner S, z * r = z ∧ r * z = z

theorem common_nil : common ([] : List S) = Set.univ := by
  ext
  simp [common]

theorem common_cons (a : S) (l : List S) : common (a :: l) = D a ∩ common l := by
  ext
  simp [common]

theorem common_append (l k : List S) : common (l ++ k) = common l ∩ common k := by
  ext
  simp only [common, Set.mem_ofPred_eq, List.mem_append, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

omit [Semigroup S] in
theorem restrict_univ : restrictId (Set.univ : Set S) = 1 := by
  apply Graph.ext
  funext x y
  exact propext (show (x ∈ (Set.univ : Set S) ∧ x = y) ↔ x = y by simp)

theorem common_mem (l : List S) : restrictId (common l) ∈ inner S := by
  induction l with
  | nil => rw [common_nil,restrict_univ]; exact (inner S).one_mem
  | cons a l ih =>
    rw [common_cons,← restrict_mul]
    exact (inner S).mul_mem (gen_mem (some a) none) ih

/-- Every word fixes all common two-sided zeros of some finite list of letters. -/
theorem finite_fixed {r : Graph S} (hr : r ∈ inner S) :
    ∃ l : List S, ∀ x ∈ common l, r.rel x x := by
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,h,rfl⟩ := e
    cases g <;> cases h
    · exact ⟨[],fun _ _ => rfl⟩
    · rename_i a
      exact ⟨[a],fun _ hx => ⟨hx a (by simp),rfl⟩⟩
    · rename_i a
      exact ⟨[a],fun _ hx => ⟨hx a (by simp),rfl⟩⟩
    · rename_i a b
      refine ⟨[a,b],fun x hx => ?_⟩
      obtain ⟨al,ar⟩ := hx a (by simp)
      obtain ⟨bl,br⟩ := hx b (by simp)
      exact ⟨⟨by rw [mul_assoc,bl,al],by rw [← mul_assoc,ar,br]⟩,by rw [bl,ar]⟩
  | one => exact ⟨[],fun _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨l,hl⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨l ++ k,fun x hx => ?_⟩
    rw [common_append] at hx
    exact ⟨x,hl x hx.1,hk x hx.2⟩

theorem fixes_zeros {r : Graph S} (hr : r ∈ inner S) {x : S} (hx : x ∈ zeros S) :
    r.rel x x := by
  obtain ⟨l,hl⟩ := finite_fixed hr
  exact hl _ (fun a _ => hx a)

theorem zero_iff : hasZero S ↔ finiteTest S := by
  constructor
  · rintro ⟨z,hz,habs⟩
    obtain ⟨l,hl⟩ := finite_fixed hz
    refine ⟨l,Set.Subset.antisymm ?_ (fun _ hx a _ => hx a)⟩
    intro x hx a
    have e : restrictId (D a) * z = z := (habs _ (gen_mem (some a) none)).2
    have p : (restrictId (D a) * z).rel x x := by rw [e]; exact hl x hx
    obtain ⟨y,hy,_⟩ := p
    exact hy.1
  · rintro ⟨l,he⟩
    refine ⟨restrictId (zeros S),he ▸ common_mem l,fun r hr => ?_⟩
    constructor
    · apply Graph.ext
      funext x y
      apply propext
      constructor
      · rintro ⟨w,⟨hx,rfl⟩,p⟩
        exact ⟨hx,(partial_map hr).1 _ _ _ (fixes_zeros hr hx) p⟩
      · rintro ⟨hx,rfl⟩
        exact ⟨x,⟨hx,rfl⟩,fixes_zeros hr hx⟩
    · apply Graph.ext
      funext x y
      apply propext
      constructor
      · rintro ⟨w,p,⟨hw,rfl⟩⟩
        obtain rfl := (partial_map hr).2 _ _ _ p (fixes_zeros hr hw)
        exact ⟨hw,rfl⟩
      · rintro ⟨hx,rfl⟩
        exact ⟨x,fixes_zeros hr hx,⟨hx,rfl⟩⟩

end InnerLocal

#print axioms InnerLocal.common_nil
#print axioms InnerLocal.common_cons
#print axioms InnerLocal.common_append
#print axioms InnerLocal.restrict_univ
#print axioms InnerLocal.common_mem
#print axioms InnerLocal.finite_fixed
#print axioms InnerLocal.fixes_zeros
#print axioms InnerLocal.zero_iff
