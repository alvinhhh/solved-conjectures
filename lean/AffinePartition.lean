import AffineDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Module

universe u
namespace AffineTiles
variable {K E : Type u} [Field K] [AddCommGroup E] [Module K E]
variable {U V : Set E} {x : E}

inductive Piece {E : Type u} (U V : Set E)
  | left
  | right
  | join (a : U) (b : V)

def piece (K : Type u) [Field K] [Module K E] : Piece U V → Set E
  | .left => U
  | .right => V
  | .join a b => (affineSpan K ({a.val, b.val} : Set E) : Set E) \ {a.val, b.val}

/-- The two tiles and the punctured lines indexed by mixed pairs form a partition. -/
def Factorization (K : Type u) [Field K] [Module K E] (U V : Set E) : Prop :=
  ∀ x : E, ∃! p : Piece U V, x ∈ piece K p

private noncomputable def tag (a : U) (b : V) (t : K) : Piece U V := by
  classical
  exact if t = 0 then .right else if t = 1 then .left else .join a b

private lemma inject_param {a b : E} (hab : a ≠ b) {s t : K}
    (he : s • a + (1-s) • b = t • a + (1-t) • b) : s = t := by
  apply smul_left_injective K (sub_ne_zero.mpr hab)
  calc
    _ = (s • a + (1-s) • b) - b := by module
    _ = _ := by rw [he]; module

private lemma tag_mem (hd : Disjoint U V) (a : U) (b : V) (t : K)
    (he : x = t • a.val + (1-t) • b.val) : x ∈ piece K (tag a b t) := by
  by_cases ht : t = 0
  · subst t; simp [tag, piece, he]
  by_cases ht' : t = 1
  · subst t; simp [tag, piece, he]
  have hab : a.val ≠ b.val := fun h ↦ Set.disjoint_left.mp hd a.property (h.symm ▸ b.property)
  rw [tag, ite_eq_right ht, ite_eq_right ht']
  constructor
  · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨1-t, by rw [AffineMap.lineMap_apply_module, sub_sub_cancel, he]⟩
  · rintro (ha | hb)
    · exact ht' (inject_param hab (t := 1) (by simpa using he.symm.trans ha))
    · exact ht (inject_param hab (t := 0) (by simpa using he.symm.trans hb))

private lemma represent (hu : U.Nonempty) (hv : V.Nonempty) {p : Piece U V}
    (h : x ∈ piece K p) :
    ∃ (a : U) (b : V) (t : K), x = t • a.val + (1-t) • b.val ∧ p = tag a b t := by
  cases p with
  | left =>
    obtain ⟨b, hb⟩ := hv
    exact ⟨⟨x,h⟩, ⟨b,hb⟩, 1, by simp, by simp [tag]⟩
  | right =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨⟨a,ha⟩, ⟨x,h⟩, 0, by simp, by simp [tag]⟩
  | join a b =>
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.1
    rw [AffineMap.lineMap_apply_module] at ht
    have ht₀ : t ≠ 0 := by
      intro he
      exact h.2 (.inl (by simpa [he] using ht.symm))
    have ht₁ : t ≠ 1 := by
      intro he
      exact h.2 (.inr (by simpa [he] using ht.symm))
    exact ⟨a, b, 1-t, by rw [sub_sub_cancel, ht], by simp [tag, sub_ne_zero.mpr ht₁.symm, ht₀]⟩

theorem factorization_iff (hu : U.Nonempty) (hv : V.Nonempty) :
    Factorization K U V ↔ Packing K U V ∧ ∀ x : E, Covers K U V x := by
  constructor
  · intro h
    have hd : Disjoint U V := Set.disjoint_left.mpr (by
      intro x hx hy
      have hbad : (Piece.left : Piece U V) = Piece.right := (h x).unique hx hy
      contradiction)
    refine ⟨⟨hd, ?_⟩, ?_⟩
    · intro a ha b hb c hc d hd' s t he
      have htag : tag (⟨a,ha⟩ : U) (⟨b,hb⟩ : V) s = tag (⟨c,hc⟩ : U) (⟨d,hd'⟩ : V) t :=
        (h _).unique (tag_mem hd _ _ s rfl) (tag_mem hd _ _ t he)
      by_cases hs : s = 0
      · subst s
        by_cases ht : t = 0
        · subst t; simp only [zero_smul, sub_zero, one_smul, zero_add] at he
          exact ⟨rfl, fun hn ↦ (hn rfl).elim, fun _ ↦ he⟩
        · by_cases ht' : t = 1 <;> simp [tag, ht, ht'] at htag
      by_cases hs' : s = 1
      · subst s
        by_cases ht : t = 1
        · subst t; simp only [one_smul, sub_self, zero_smul, add_zero] at he
          exact ⟨rfl, fun _ ↦ he, fun hn ↦ (hn rfl).elim⟩
        · by_cases ht' : t = 0 <;> simp [tag, ht, ht'] at htag
      by_cases ht : t = 0
      · simp [tag, ht, hs, hs'] at htag
      by_cases ht' : t = 1
      · simp [tag, ht', hs, hs'] at htag
      simp [tag, hs, hs', ht, ht'] at htag
      obtain ⟨rfl, rfl⟩ := htag
      exact ⟨inject_param (a := a) (b := b) (fun e ↦ Set.disjoint_left.mp hd ha (e.symm ▸ hb)) he,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    · intro x
      obtain ⟨p, hp, -⟩ := h x
      obtain ⟨a, b, t, he, -⟩ := represent hu hv hp
      exact ⟨a, a.property, b, b.property, t, he⟩
  · rintro ⟨h, hc⟩ x
    obtain ⟨a, ha, b, hb, s, he⟩ := hc x
    refine ⟨tag (⟨a,ha⟩ : U) (⟨b,hb⟩ : V) s, tag_mem h.1 _ _ s he, ?_⟩
    intro p hp
    obtain ⟨⟨c,hc⟩, ⟨d,hd⟩, t, he', rfl⟩ := represent hu hv hp
    obtain ⟨rfl, hac, hbd⟩ := h.2 a ha b hb c hc d hd s t (he.symm.trans he')
    by_cases hs : s = 0
    · simp [tag, hs]
    by_cases ht : s = 1
    · simp [tag, ht]
    obtain rfl := hac hs
    obtain rfl := hbd ht
    rfl

end AffineTiles
