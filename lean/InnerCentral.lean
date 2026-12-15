import InnerZero

namespace InnerLocal
open InnerMatrix
variable {S : Type} [Semigroup S]

/-- Each natural conjugacy pair has exactly the same two-sided local units. -/
def sameUnits (S : Type) [Semigroup S] : Prop :=
  ∀ x y : S, natural x y → ∀ a, x ∈ D a ↔ y ∈ D a

/-- The Clifford condition in an inverse monoid is centrality of all idempotents. -/
def clifford (S : Type) [Semigroup S] : Prop :=
  ∀ e ∈ inner S, e * e = e → ∀ r ∈ inner S, e * r = r * e

def dom (r : Graph S) : Set S := {x | ∃ y, r.rel x y}

omit [Semigroup S] in
theorem restrict_dom (A : Set S) : dom (restrictId A) = A := by
  ext x
  exact ⟨fun ⟨_,p⟩ => p.1,fun hx => ⟨x,hx,rfl⟩⟩

omit [Semigroup S] in
theorem equals_restrict {r : Graph S} (h : diagonal r) : r = restrictId (dom r) := by
  apply Graph.ext
  funext x y
  apply propext
  constructor
  · intro p
    exact ⟨⟨y,p⟩,h x y p⟩
  · rintro ⟨⟨z,p⟩,rfl⟩
    obtain rfl := h _ _ p
    exact p

omit [Semigroup S] in
theorem commutes (A : Set S) (r : Graph S) :
    restrictId A * r = r * restrictId A ↔ ∀ x y, r.rel x y → (x ∈ A ↔ y ∈ A) := by
  have l (x y : S) : (restrictId A * r).rel x y ↔ x ∈ A ∧ r.rel x y := by
    constructor
    · rintro ⟨z,⟨hx,rfl⟩,p⟩
      exact ⟨hx,p⟩
    · exact fun h => ⟨x,⟨h.1,rfl⟩,h.2⟩
  have k (x y : S) : (r * restrictId A).rel x y ↔ y ∈ A ∧ r.rel x y := by
    constructor
    · rintro ⟨z,p,⟨hz,rfl⟩⟩
      exact ⟨hz,p⟩
    · exact fun h => ⟨y,h.2,h.1,rfl⟩
  constructor
  · intro he x y p
    have e := l x y
    rw [he,k] at e
    exact ⟨fun h => (e.mpr ⟨h,p⟩).1, fun h => (e.mp ⟨h,p⟩).1⟩
  · intro h
    apply Graph.ext
    funext x y
    apply propext
    rw [l,k]
    exact ⟨fun t => ⟨(h _ _ t.2).mp t.1,t.2⟩, fun t => ⟨(h _ _ t.2).mpr t.1,t.2⟩⟩

theorem preserves (h : sameUnits S) {r : Graph S} (hr : r ∈ inner S) :
    ∀ x y, r.rel x y → ∀ a, (x ∈ D a ↔ y ∈ D a) := by
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,k,rfl⟩ := e
    exact fun x y p => h x y ⟨g,k,p⟩
  | one =>
    intro x y p a
    rw [show x = y from p]
  | mul a b _ _ ha hb =>
    rintro x y ⟨z,p,q⟩ c
    exact (ha _ _ p c).trans (hb _ _ q c)

theorem preserves_common (h : sameUnits S) {r : Graph S} (hr : r ∈ inner S)
    (x y : S) (p : r.rel x y) (l : List S) : x ∈ common l ↔ y ∈ common l :=
  ⟨fun hx a ha => (preserves h hr x y p a).mp (hx a ha),
    fun hy a ha => (preserves h hr x y p a).mpr (hy a ha)⟩

theorem basic_domain (a b : S) : dom (gen (some a) (some b)) = D (a * b) := by
  ext x
  exact ⟨fun ⟨_,t⟩ => t.1, fun hx => ⟨b * x * a,hx,rfl⟩⟩

theorem common_one (a : S) : common [a] = D a := by
  rw [common_cons,common_nil,Set.inter_univ]

/-- In the invariant case, the domain of a word is the intersection of
the domains of its letters, with no preimages needed. -/
theorem domain_list (h : sameUnits S) {r : Graph S} (hr : r ∈ inner S) :
    ∃ l : List S, dom r = common l := by
  have e : dom (1 : Graph S) = common [] := by
    rw [common_nil,← restrict_dom (Set.univ : Set S),restrict_univ]
  induction hr using Submonoid.closure_induction with
  | mem r p =>
    obtain ⟨g,k,rfl⟩ := p
    cases g <;> cases k
    · exact ⟨[],e⟩
    · rename_i b
      exact ⟨[b], (restrict_dom _).trans (common_one b).symm⟩
    · rename_i a
      exact ⟨[a], (restrict_dom _).trans (common_one a).symm⟩
    · rename_i a b
      exact ⟨[a*b], (basic_domain a b).trans (common_one _).symm⟩
  | one => exact ⟨[],e⟩
  | mul a b ha _ ia ib =>
    obtain ⟨l,hl⟩ := ia
    obtain ⟨k,hk⟩ := ib
    refine ⟨l ++ k, ?_⟩
    rw [common_append,← hl]
    ext x
    constructor
    · rintro ⟨y,z,p,q⟩
      have hzb : z ∈ dom b := ⟨y,q⟩
      rw [hk] at hzb
      exact ⟨⟨z,p⟩,(preserves_common h ha x z p k).mpr hzb⟩
    · rintro ⟨⟨z,p⟩,hx⟩
      have hz := (preserves_common h ha x z p k).mp hx
      rw [← hk] at hz
      obtain ⟨y,q⟩ := hz
      exact ⟨y,z,p,q⟩

theorem clifford_iff : clifford S ↔ sameUnits S := by
  constructor
  · rintro h x y ⟨g,k,p⟩ a
    have he : restrictId (D a) * restrictId (D a) = restrictId (D a) := by
      rw [restrict_mul,Set.inter_self]
    exact (commutes (D a) _).mp
      (h _ (gen_mem (some a) none) he _ (gen_mem g k)) x y p
  · intro h e he hi r hr
    obtain ⟨l,hl⟩ := domain_list h he
    rw [equals_restrict ((idem_iff he).mp hi),hl,commutes]
    exact fun x y p => preserves_common h hr x y p l

end InnerLocal

#print axioms InnerLocal.restrict_dom
#print axioms InnerLocal.equals_restrict
#print axioms InnerLocal.commutes
#print axioms InnerLocal.preserves
#print axioms InnerLocal.preserves_common
#print axioms InnerLocal.basic_domain
#print axioms InnerLocal.common_one
#print axioms InnerLocal.domain_list
#print axioms InnerLocal.clifford_iff
