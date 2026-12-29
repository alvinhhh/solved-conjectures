import CubeBalance
import CubePropagate

namespace CubeLayer
open Finset
open scoped Classical

variable {n : ℕ} {C : Type} {E : Edges n C} {R : LayerMarks n C}

/-- The two antipodes exhaust their color. A marked face mate would force
the same color on their common edge and so give a third mark. -/
private theorem double_mate_unmarked (hn : 5 ≤ n) (hc : Chosen E R)
    (hu : EdgeUnique E) (hf : Forces E R) (hs : ∀ c x y, E c x y → E c y x)
    (ha : ∀ i x c d, R i c x → R i d (antipode x i) → c = d)
    {i k : Fin n} {x : Vertex n} (hd : Double R i x) (hk : k ≠ i) :
    i ∉ marked R (mate x i k) := by
  intro hm
  obtain ⟨c, hx⟩ := mem_marked.mp hd.1
  obtain ⟨d, hy⟩ := mem_marked.mp hd.2
  obtain ⟨e, hz⟩ := mem_marked.mp hm
  have hcd := ha i x c d hx hy
  subst d
  have hce : c = e := by
    apply hu x i k c e hk.symm (hf x i k c hk.symm hx)
    apply hs
    have hinv : mate (mate x i k) i k = x := partner_involution x i (some k)
    simpa only [hinv] using hf (mate x i k) i k e hk.symm hz
  subst e
  obtain ⟨u, v, _, _, _, _, _, marks⟩ := hc i (x i) c
  have clash {a b z : Vertex n} (p : a = u ∨ a = v) (q : b = u ∨ b = v)
      (r : z = u ∨ z = v) : a = b ∨ a = z ∨ b = z := by
    rcases p with rfl | rfl <;> rcases q with rfl | rfl <;>
      rcases r with rfl | rfl <;> simp
  have eq := clash ((marks x rfl).mp hx)
    ((marks _ (partner_fixed x i none)).mp hy)
    ((marks _ (partner_fixed x i (some k))).mp hz)
  have h₀ := hamming_self x
  have h₁ := hamming_antipode x i
  have h₂ := hamming_mate x hk.symm
  change x = antipode x i ∨ x = mate x i k ∨ antipode x i = mate x i k at eq
  rcases eq with e | e | e
  · rw [← e] at h₁
    omega
  · rw [← e] at h₂
    omega
  · rw [e] at h₁
    omega

/-- At half density, a single double pair forces alternating double and
empty pairs throughout the layer. -/
theorem double_parity (hn : 5 ≤ n) (hc : Chosen E R) (hu : EdgeUnique E)
    (hf : Forces E R) (hs : ∀ c x y, E c x y → E c y x)
    (ha : ∀ i x c d, R i c x → R i d (antipode x i) → c = d)
    {i : Fin n} {b : Bool}
    (h : 2 * ((OnLayer i b).filter (fun x => i ∈ marked R x)).card = (OnLayer i b).card) :
    SingleLayer R i b ∨
      ((∀ x : Vertex n, x i = b → (i ∈ marked R (antipode x i) ↔ i ∈ marked R x)) ∧
        ∃ p : ℕ, p < 2 ∧ ∀ x : Vertex n, x i = b → (i ∈ marked R x ↔ parity x = p)) := by
  have de : ∀ x : Vertex n, x i = b → Double R i x → ∀ k, k ≠ i →
      EmptyPair R i (flip x k) := by
    intro x _ hd k hk
    have inv : antipode (antipode x i) i = x := partner_involution x i none
    have da : Double R i (antipode x i) := ⟨hd.2, by rw [inv]; exact hd.1⟩
    have e₁ : flip x k = mate (antipode x i) i k := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [flip, mate, antipode, hk]
      · by_cases hi : j = i
        · subst j
          simp [flip, mate, antipode, hk.symm]
        · simp [flip, mate, antipode, hj, hi]
    have e₂ : antipode (flip x k) i = mate x i k := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [flip, mate, antipode, hk]
      · simp [flip, mate, antipode, hj]
    exact ⟨e₁.symm ▸ double_mate_unmarked hn hc hu hf hs ha da hk,
      e₂.symm ▸ double_mate_unmarked hn hc hu hf hs ha hd hk⟩
  have ed := balance_pairs h de
  by_cases existsDouble : ∃ a : Vertex n, a i = b ∧ Double R i a
  · obtain ⟨a, ha', hd⟩ := existsDouble
    have pairs (x : Vertex n) (hx : x i = b) : Double R i x ∨ EmptyPair R i x := by
      refine propagate (x := a) (y := x) {i} (by simpa using hx.trans ha'.symm)
        (fun z => Double R i z ∨ EmptyPair R i z) (.inl hd) ?_
      intro z hz hp k hk
      have hzi := (hz i (mem_singleton_self i)).trans ha'
      have hki : k ≠ i := by simpa using hk
      exact hp.elim (fun d => .inr (de z hzi d k hki)) (fun e => .inl (ed z hzi e k hki))
    right
    constructor
    · intro x hx
      rcases pairs x hx with d | e
      · exact iff_of_true d.2 d.1
      · exact iff_of_false e.2 e.1
    · apply parity_on_layer
      intro x hx k hk
      rcases pairs x hx with d | e
      · exact iff_of_false (de x hx d k hk).1 (not_not.mpr d.1)
      · exact iff_of_true (ed x hx e k hk).1 e.1
  · exact .inl (no_double_single hn (fun x hx hd => existsDouble ⟨x, hx, hd⟩) ed)

end CubeLayer
