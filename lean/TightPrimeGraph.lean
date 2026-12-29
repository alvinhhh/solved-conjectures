import TightSolution
import TightPrime

/-! The weighted covering argument applied to tight Cayley embeddings. -/

namespace TightCayley

open scoped Classical

namespace Pattern.Layout

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H]
    (L : P.Layout H) [Fintype D] {k : ℕ}

noncomputable def indicator (w : H) : ℕ :=
  if ∃ x : V, L.pos x = w then 0 else 1

omit [Fintype D] in
theorem indicator_le (w : H) : L.indicator w ≤ 1 := by
  unfold indicator
  split <;> decide

theorem cover (hw : L.Boundary) (hr : P.Regular k) :
    Tiling.Covers (Tiling.pad L.dir (Fintype.card D-k)) L.indicator (Fintype.card D-k) := by
  intro w
  have e := Tiling.pad_sum L.dir L.indicator w (Fintype.card D-k) 1
  simp only [one_smul] at e
  rw [e]
  by_cases h : ∃ x : V, L.pos x = w
  · obtain ⟨x,rfl⟩ := h
    have row (s : D) :
        L.indicator (L.pos x + L.dir s) = if s ∈ (Finset.univ \ P.directions x) then 1 else 0 := by
      simp only [indicator,← L.used_iff,Finset.mem_sdiff,Finset.mem_univ,true_and,
        P.mem_directions,ite_not]
    have base : L.indicator (L.pos x) = 0 := by
      rw [indicator, ite_eq_left (show ∃ y, L.pos y = L.pos x from ⟨x,rfl⟩)]
    simp only [row,base,mul_zero,add_zero]
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (fun s => s ∈ (Finset.univ \ P.directions x)) =
        (Finset.univ \ P.directions x) := by ext; simp
    rw [eq,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hr x]
  · have row (s : D) : L.indicator (w + L.dir s) = 0 := by
      rw [indicator,ite_eq_left (hw w h s)]
    have base : L.indicator w = 1 := by rw [indicator, ite_eq_right h]
    simp only [row, Finset.sum_const_zero,base,mul_one,zero_add]

theorem prime_defect [Nonempty D] (hw : L.Boundary) (hr : P.Regular k)
    (hd : k < Fintype.card D) (hp : (2 * Fintype.card D - k).Prime) :
    Fintype.card D - k = 1 :=
  Tiling.weighted_prime (L.cover hw hr) hp (by omega) (by omega) L.indicator_le

end Pattern.Layout

variable {V : Type} {G : V → V → Prop} [Fintype V] [Nonempty V] {k d : ℕ}

theorem Tight.prime (ht : Tight G k d) (hr : Regular G k) (hk : 0 < k)
    (hp : (2*d-k).Prime) : d = k+1 := by
  have hd := (ht.degrees hr hk).1
  obtain ⟨A,I,F,E,_,eq⟩ := ht
  have lab : Labels G E.pattern := E.induced
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have e := E.layout.prime_defect (E.independent hr eq) (lab.regular hr)
    (by simpa only [Fintype.card_fin] using hd)
    (by simpa only [Fintype.card_fin] using hp)
  rw [Fintype.card_fin] at e
  omega

theorem Tight.cubic (ht : Tight G 3 d) (hr : Regular G 3) : d = 4 ∨ d = 6 := by
  obtain ⟨lo,hi,_⟩ := ht.degrees hr (by decide)
  have h : d ≠ 5 := by
    rintro rfl
    have := ht.prime hr (by decide) (by decide)
    omega
  omega

end TightCayley
