import TwinForce
import TwinOrbit
import TwinLabels

namespace TwinTrade

variable {I P G : Type}

/-- Every embedding generates the full group. -/
def MinimalRep (p : Pattern I P) (G : Type) [AddCommGroup G] : Prop :=
  Embeds p G ∧ ∀ (r : Row I P → G) (c s : Label I → G),
    Function.Injective r → Function.Injective c → Function.Injective s →
    (∀ x, r (row x) + c (col p x) + s (white p x) = 0) →
    ∀ L : AddSubgroup G, (∀ i, r i ∈ L) → (∀ i, c i ∈ L) → (∀ i, s i ∈ L) → L = ⊤

theorem minimal_iff [Fintype I] {n : ℕ} (hc : Fintype.card I = 2 ^ n)
    (p : Pattern I P) (hp : Embeds p (Cube (n+1))) (G : Type) [AddCommGroup G] :
    MinimalRep p G ↔ Nonempty (Cube (n+1) ≃+ G) := by
  constructor
  · rintro ⟨hg,hm⟩
    obtain ⟨f,hf⟩ := necessary hc p hg
    obtain ⟨r,c,s,hr,hc',hs,e⟩ := hp
    have ht : f.range = ⊤ := by
      apply hm (f ∘ r) (f ∘ c) (f ∘ s) (hf.comp hr) (hf.comp hc') (hf.comp hs)
      · intro x
        simpa only [Function.comp_apply,map_add,map_zero] using congrArg f (e x)
      · exact fun i => ⟨r i,rfl⟩
      · exact fun i => ⟨c i,rfl⟩
      · exact fun i => ⟨s i,rfl⟩
    exact ⟨AddEquiv.ofBijective f ⟨hf,AddMonoidHom.range_eq_top.mp ht⟩⟩
  · rintro ⟨f⟩
    refine ⟨transfer hp f.toAddMonoidHom f.injective,?_⟩
    intro r c s hr hc' hs e L lr lc ls
    have he : Embeds p L := by
      let a (i) : L := ⟨r i,lr i⟩
      let b (i) : L := ⟨c i,lc i⟩
      let d (i) : L := ⟨s i,ls i⟩
      exact ⟨a,b,d,fun _ _ h => hr (congrArg Subtype.val h),
        fun _ _ h => hc' (congrArg Subtype.val h),fun _ _ h => hs (congrArg Subtype.val h),
        fun x => Subtype.ext (e x)⟩
    obtain ⟨g,hg⟩ := necessary hc p he
    have h : Function.Injective (fun x => f.symm (g x : G)) :=
      f.symm.injective.comp (Subtype.val_injective.comp hg)
    refine top_unique fun x _ => ?_
    obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp h) (f.symm x)
    exact f.symm.injective hy ▸ (g y).property

/-- The Euler characteristic is the number of vertices minus the number of white cells. -/
def Result [Fintype I] [Fintype P] (p : Pattern I P) (k g : ℕ) : Prop :=
  Pairs p ∧ OneCycle p row ∧ OneCycle p (col p) ∧ SymbolCycles p ∧ Connected p ∧
  Fintype.card (Row I P) + 2 * Fintype.card (Label I) + 2 * g =
    Fintype.card (Cell I P) + 2 ∧
  Fintype.card (Cell I P) = 5 * 2 ^ (k - 1) + 4 * g ∧
  ∀ (G : Type) [AddCommGroup G],
    (Embeds p G ↔ ∃ f : Cube k →+ G, Function.Injective f) ∧
    (MinimalRep p G ↔ Nonempty (Cube k ≃+ G))

private theorem finish {F : Type} [Field F] [Fintype F] [CharP F 2] [Fintype P]
    {n g : ℕ} (hc : Fintype.card F = 2 ^ n) (hg : Fintype.card P = 2 * g)
    (u : F) (hu : Generator u) (p : Pattern F P) (tag : P → Bool) (ht : Placed p u tag) :
    Result p (n+1) g := by
  obtain ⟨r,c,s⟩ := stars p
  obtain ⟨e⟩ := cube_model hc
  have hp : Embeds p (Cube (n+1)) :=
    transfer (labels p u hu tag ht) e.toAddMonoidHom e.injective
  refine ⟨pairs p,r,c,s,connected p,?_,?_,?_⟩
  · simp only [Row, Label, Cell, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, hg]
    omega
  · simp only [Cell, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hc, hg,
      Nat.add_sub_cancel]
    omega
  · intro G _
    exact ⟨⟨necessary hc p,fun ⟨f,hf⟩ => transfer hp f hf⟩,minimal_iff hc p hp G⟩

/-- One constituent, at every prescribed rank at least three, in each of two fixed genera. -/
theorem question_four (k : ℕ) (hk : 3 ≤ k) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2 ^ (k-1) ∧
      (∃ p : Pattern I Bool, Result p k 1) ∧ (∃ p : Pattern I Empty, Result p k 0) := by
  cases k with
  | zero => omega
  | succ n =>
    let F := GaloisField 2 n
    let _ : Fintype F := Fintype.ofFinite F
    have hc : Fintype.card F = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 n (by omega)
    have hn : 4 ≤ Fintype.card F := by
      rw [hc]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
    obtain ⟨u,hu⟩ := generator_exists hn
    obtain ⟨⟨p,a⟩,⟨q,b⟩⟩ := patterns u hu
    exact ⟨F,inferInstance,hc,⟨q,finish hc (by decide) u hu q id b⟩,
      ⟨p,finish hc (by decide) u hu p Empty.elim a⟩⟩

end TwinTrade

#print axioms TwinTrade.MinimalRep
#print axioms TwinTrade.minimal_iff
#print axioms TwinTrade.Result
#print axioms TwinTrade.question_four
