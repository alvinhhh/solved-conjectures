import WalkEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-! At fixed order and edge count there are finitely many possible peaks,
even though the ambient vertex labels range over all natural numbers. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {n m : ℕ} {M : ℝ}

def arcSet (F : Graph ℕ) : Finset (ℕ × ℕ) :=
  F.V.biUnion (fun z => (F.N z).image (fun w => (z,w)))

lemma mem_arcSet (F : Graph ℕ) (x y : ℕ) : (x,y) ∈ F.arcSet ↔ y ∈ F.N x := by
  constructor
  · intro h
    obtain ⟨z,_,he⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,he⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hw
  · intro h
    exact mem_biUnion.mpr ⟨x,F.mem_of_adj h,mem_image.mpr ⟨y,h,rfl⟩⟩

lemma arcSet_subset (F : Graph ℕ) : F.arcSet ⊆ F.V ×ˢ F.V := by
  rintro ⟨x,y⟩ h
  have hv := (F.mem_arcSet x y).mp h
  exact mem_product.mpr ⟨F.mem_of_adj hv,F.sub x hv⟩

lemma determined {F G : Graph ℕ} (hv : F.V = G.V) (he : F.arcSet = G.arcSet) : F = G := by
  have hh : F.N = G.N := by
    funext x
    ext y
    rw [← mem_arcSet,← mem_arcSet,he]
  cases F
  cases G
  cases hv
  cases hh
  rfl

lemma range_witness (h : M ∈ Values n m) :
    ∃ F : Graph ℕ, F.V = range n ∧ F.Peak M := by
  obtain ⟨G,hc,hn,_,hp⟩ := h
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_map_finset_eq G.V (range n) (by simpa using hn)
  obtain ⟨F,e⟩ := relabel_exists G σ.injective
  rw [map_eq_image] at hs
  exact ⟨F,e.verts.trans hs,e.peak hc hp⟩

theorem values_finite (n m : ℕ) : (Values n m).Finite := by
  classical
  let T := (range n ×ˢ range n).powerset
  have h (a : Values n m) := range_witness a.property
  let G := fun a => (h a).choose
  have hv (a : Values n m) : (G a).V = range n := (h a).choose_spec.1
  have hp (a : Values n m) : (G a).Peak a.val := (h a).choose_spec.2
  have hs (a : Values n m) : (G a).arcSet ∈ T := by
    apply mem_powerset.mpr
    simpa only [hv a] using (G a).arcSet_subset
  let code : Values n m → T := fun a => ⟨(G a).arcSet,hs a⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro a b hab
  have he : (G a).arcSet = (G b).arcSet := congrArg Subtype.val hab
  have heq := determined ((hv a).trans (hv b).symm) he
  have hk := hp a
  rw [heq] at hk
  exact Subtype.ext (hk.unique (hp b))

theorem minimum_exists (hn : (Values n m).Nonempty) : ∃ a, IsLeast (Values n m) a := by
  classical
  let S := (values_finite n m).toFinset
  have hs : (S : Set ℝ) = Values n m := Set.Finite.coe_toFinset _
  have h : S.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,show x ∈ (S : Set ℝ) by rwa [hs]⟩
  exact ⟨S.min' h,hs ▸ S.isLeast_min' h⟩

end WalkExtrema.Graph
