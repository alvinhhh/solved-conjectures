import ActionWires

namespace ActionTable
open InnerMatrix
variable {G X : Type} [Group G] [MulAction G X]

/-- Read the graph by checking all its pairs of coordinate values. -/
def decode (G : Type) [Group G] [MulAction G X] (T : PairTable X) :
    Graph (Equivariant G X) :=
  ⟨fun a b => Fits T (Sum.elim a.val b.val)⟩

theorem decode_spec {T : PairTable X} {r : Graph (Equivariant G X)}
    (h : Represents T r) : decode G T = r := by
  apply Graph.ext
  funext x y
  apply propext
  change Fits T (Sum.elim x.val y.val) ↔ _
  rw [h.2]
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    rwa [← map_ext ha,← map_ext hb]
  · exact fun e => ⟨x,y,rfl,rfl,e⟩

theorem canonical {T U : PairTable X} {r : Graph (Equivariant G X)}
    (ht : Represents T r) (hu : Represents U r) : T = U := by
  apply exact_ext ht.1 hu.1
  intro v
  have e : v = Sum.elim (fun x => v (.inl x)) (fun x => v (.inr x)) := by
    funext i
    cases i <;> rfl
  rw [e,ht.2,hu.2]

variable [Fintype X]

theorem represents_product {T U : PairTable X} {r s : Graph (Equivariant G X)}
    (ht : Represents T r) (hu : Represents U s) : Represents (product T U) (r * s) := by
  refine ⟨product_exact ht.1 hu.1,?_⟩
  intro x z
  rw [product_spec ht.1 hu.1]
  constructor
  · rintro ⟨y,p,q⟩
    obtain ⟨a,b,ha,hb,f⟩ := (ht.2 x y).mp p
    obtain ⟨c,d,hc,hd,g⟩ := (hu.2 y z).mp q
    have bc : b = c := map_ext (hb.trans hc.symm)
    subst c
    exact ⟨a,d,ha,hd,b,f,g⟩
  · rintro ⟨a,d,rfl,rfl,b,f,g⟩
    exact ⟨b.val,(ht.2 _ _).mpr ⟨a,b,rfl,rfl,f⟩,(hu.2 _ _).mpr ⟨b,d,rfl,rfl,g⟩⟩

/-- Finite closure rule on tables. It uses the action, two equivariant
    choices for each initial table, and the local elimination operation. -/
inductive Generated (G : Type) [Group G] [MulAction G X] : PairTable X → Prop where
  | base (g h : Equivariant G X) : Generated G (generator g h)
  | join {T U : PairTable X} : Generated G T → Generated G U → Generated G (product T U)

theorem sound {T : PairTable X} (ht : Generated G T) :
    decode G T ∈ Inn (Equivariant G X) ∧ Represents T (decode G T) := by
  induction ht with
  | base g h =>
    rw [decode_spec (generator_spec g h)]
    exact ⟨Submonoid.subset_closure ⟨g,h,rfl⟩,generator_spec g h⟩
  | join _ _ ih jh =>
    have rep := represents_product ih.2 jh.2
    rw [decode_spec rep]
    exact ⟨(Inn _).mul_mem ih.1 jh.1,rep⟩

omit [Fintype X] in
theorem unit_graph : phi (1 : Equivariant G X) 1 = 1 := by
  apply Graph.ext
  funext x y
  change (_ ∧ _ ∧ _) = (x = y)
  simp

theorem complete {r : Graph (Equivariant G X)} (h : r ∈ Inn (Equivariant G X)) :
    ∃ T : PairTable X, Generated G T ∧ Represents T r := by
  induction h using Submonoid.closure_induction with
  | mem r hr =>
    obtain ⟨g,h,rfl⟩ := hr
    exact ⟨_,.base g h,generator_spec g h⟩
  | one =>
    exact ⟨_,.base 1 1,by rw [← unit_graph]; exact generator_spec _ _⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨_,ht,pt⟩ := ih
    obtain ⟨_,hu,pu⟩ := jh
    exact ⟨_,.join ht hu,represents_product pt pu⟩

/-- Canonical finite description for every finite action, including an empty
    set of points and actions of nonabelian groups. -/
theorem problem_7_7 (G X : Type) [Group G] [MulAction G X] [Fintype X] :
    (∀ r : Graph (Equivariant G X),
      r ∈ Inn (Equivariant G X) ↔ ∃! T : PairTable X, Generated G T ∧ decode G T = r) ∧
    (∀ T U : PairTable X, Generated G T → Generated G U →
      decode G (product T U) = decode G T * decode G U) ∧
    (∀ g h : Equivariant G X, decode G (generator g h) = phi g h) := by
  refine ⟨fun r => ?_,fun T U h k => decode_spec (represents_product (sound h).2 (sound k).2),
    fun g h => decode_spec (generator_spec g h)⟩
  constructor
  · intro h
    obtain ⟨T,ht,p⟩ := complete h
    refine ⟨T,⟨ht,decode_spec p⟩,?_⟩
    rintro U ⟨hu,rfl⟩
    exact canonical (sound hu).2 p
  · rintro ⟨T,⟨ht,rfl⟩,_⟩
    exact (sound ht).1

end ActionTable

#print axioms ActionTable.decode_spec
#print axioms ActionTable.canonical
#print axioms ActionTable.represents_product
#print axioms ActionTable.sound
#print axioms ActionTable.unit_graph
#print axioms ActionTable.complete
#print axioms ActionTable.problem_7_7
