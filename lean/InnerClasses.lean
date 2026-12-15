import InnerCentral

namespace InnerLocal
open InnerMatrix
variable {S : Type} [Semigroup S]

def trivialClasses (S : Type) [Semigroup S] : Prop :=
  ∀ x y : S, natural x y → x = y

def nested (S : Type) [Semigroup S] : Prop := ∀ a b : S, D a ⊆ D b ∨ D b ⊆ D a

def semilattice (S : Type) [Semigroup S] : Prop :=
  (∀ r ∈ inner S, r * r = r) ∧ (∀ r ∈ inner S, ∀ s ∈ inner S, r * s = s * r)

def chain (S : Type) [Semigroup S] : Prop :=
  semilattice S ∧ ∀ r ∈ inner S, ∀ s ∈ inner S, r * s = r ∨ r * s = s

theorem all_diagonal (h : trivialClasses S) {r : Graph S} (hr : r ∈ inner S) :
    diagonal r := by
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,k,rfl⟩ := e
    exact fun x y p => h x y ⟨g,k,p⟩
  | one => exact fun _ _ p => p
  | mul a b _ _ ha hb =>
    rintro x y ⟨z,p,q⟩
    exact (ha _ _ p).trans (hb _ _ q)

theorem trivial_same (h : trivialClasses S) : sameUnits S := by
  intro x y p a
  rw [h _ _ p]

theorem semilattice_iff : semilattice S ↔ trivialClasses S := by
  constructor
  · rintro h x y ⟨g,k,p⟩
    exact (idem_iff (gen_mem g k)).mp (h.1 _ (gen_mem g k)) x y p
  · intro h
    have idm : ∀ r ∈ inner S, r * r = r :=
      fun _ hr => (idem_iff hr).mpr (all_diagonal h hr)
    exact ⟨idm,fun r hr => clifford_iff.mpr (trivial_same h) r hr (idm r hr)⟩

/-- For Clifford monoids the idempotents are precisely the finite intersections. -/
theorem idempotents (h : sameUnits S) (r : Graph S) :
    r ∈ inner S ∧ r * r = r ↔ ∃ l : List S, r = restrictId (common l) := by
  constructor
  · rintro ⟨hr,hi⟩
    obtain ⟨l,hl⟩ := domain_list h hr
    exact ⟨l,(equals_restrict ((idem_iff hr).mp hi)).trans (congrArg restrictId hl)⟩
  · rintro ⟨l,rfl⟩
    exact ⟨common_mem l,by rw [restrict_mul,Set.inter_self]⟩

private theorem reduce (h : nested S) (l : List S) :
    common l = Set.univ ∨ ∃ a : S, common l = D a := by
  induction l with
  | nil => exact .inl common_nil
  | cons a l ih =>
    rw [common_cons]
    right
    rcases ih with e | ⟨b,e⟩
    · exact ⟨a,by rw [e,Set.inter_univ]⟩
    rw [e]
    rcases h a b with p | p
    · exact ⟨a,Set.inter_eq_self_of_subset_left p⟩
    · exact ⟨b,Set.inter_eq_self_of_subset_right p⟩

private theorem compare_common (h : nested S) (l k : List S) :
    common l ⊆ common k ∨ common k ⊆ common l := by
  rcases reduce h l with e | ⟨a,e⟩
  · exact .inr (e.symm ▸ Set.subset_univ _)
  rcases reduce h k with f | ⟨b,f⟩
  · left; rw [f]; exact Set.subset_univ _
  rw [e,f]
  exact h a b

theorem chain_iff : chain S ↔ trivialClasses S ∧ nested S := by
  constructor
  · intro h
    refine ⟨semilattice_iff.mp h.1,fun a b => ?_⟩
    have ja : restrictId (D a) ∈ inner S := gen_mem (some a) none
    have jb : restrictId (D b) ∈ inner S := gen_mem (some b) none
    have p := h.2 _ ja _ jb
    rw [restrict_mul] at p
    rcases p with e | e
    · have he := congrArg dom e
      rw [restrict_dom,restrict_dom] at he
      exact .inl fun x hx => (show x ∈ D a ∩ D b by rw [he]; exact hx).2
    · have he := congrArg dom e
      rw [restrict_dom,restrict_dom] at he
      exact .inr fun x hx => (show x ∈ D a ∩ D b by rw [he]; exact hx).1
  · rintro ⟨h,t⟩
    have s := semilattice_iff.mpr h
    refine ⟨s,fun r hr u hu => ?_⟩
    obtain ⟨l,eq⟩ := (idempotents (trivial_same h) r).mp ⟨hr,s.1 r hr⟩
    obtain ⟨k,ef⟩ := (idempotents (trivial_same h) u).mp ⟨hu,s.1 u hu⟩
    rw [eq,ef,restrict_mul]
    rcases compare_common t l k with q | q
    · exact .inl (congrArg restrictId (Set.inter_eq_self_of_subset_left q))
    · exact .inr (congrArg restrictId (Set.inter_eq_self_of_subset_right q))

/-- The three classes named in Araújo et al., Problem 7.13, with the
zero requirement included even when the semigroup is infinite. -/
theorem problem_7_13 (S : Type) [Semigroup S] :
    ((hasZero S ∧ clifford S) ↔ (finiteTest S ∧ sameUnits S)) ∧
    ((hasZero S ∧ semilattice S) ↔ (finiteTest S ∧ trivialClasses S)) ∧
    ((hasZero S ∧ chain S) ↔ (finiteTest S ∧ trivialClasses S ∧ nested S)) := by
  rw [zero_iff,clifford_iff,semilattice_iff,chain_iff]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end InnerLocal

#print axioms InnerLocal.all_diagonal
#print axioms InnerLocal.trivial_same
#print axioms InnerLocal.semilattice_iff
#print axioms InnerLocal.idempotents
#print axioms InnerLocal.chain_iff
#print axioms InnerLocal.problem_7_13
