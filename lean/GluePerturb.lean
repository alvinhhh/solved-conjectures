import Wedge

/-! Changing a primitive count inside two fixed coordinate cutoffs and two
fixed-width strips changes the count by at most a linear error. -/

open Finset
noncomputable section
namespace Gluing

private def band (m q K x y : ℕ) : Prop :=
  q*x ≤ m*y + K ∧ m*y ≤ q*x + K

/-- For each fixed x, the offset from the lower edge is an integer in [0,2K].
Positivity of m makes this offset determine y. -/
private theorem band_card {m : ℕ} (hm : 0 < m) (q K N : ℕ) :
    #(lattice (band m q K) N) ≤ N*(2*K+1) := by
  let f := fun z : ℕ × ℕ => (z.1, m*z.2 + K - q*z.1)
  have hc : #(lattice (band m q K) N) ≤ #(Icc 1 N ×ˢ range (2*K+1)) := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx, _, hl, hu⟩ := (mem_lattice ..).mp hz
      exact mem_product.mpr ⟨mem_Icc.mpr hx,
        mem_range.mpr (by change m*y + K - q*x < 2*K+1; omega)⟩
    · rintro ⟨x,y⟩ hz ⟨u,v⟩ hw he
      obtain ⟨_, _, h₁, _⟩ := (mem_lattice ..).mp hz
      obtain ⟨_, _, h₂, _⟩ := (mem_lattice ..).mp hw
      have hxu : x = u := congrArg Prod.fst he
      subst u
      have hxy : m*y + K - q*x = m*v + K - q*x := congrArg Prod.snd he
      exact Prod.ext rfl (Nat.mul_left_cancel hm (show m*y = m*v by omega))
  simpa [Nat.card_Icc] using hc

private theorem outside_card {P Q : ℕ → ℕ → Prop} {N : ℕ}
    (E : Finset (ℕ × ℕ))
    (h : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → Nat.Coprime x y →
      (P x y → Q x y)) :
    #(primitive P N) ≤ #(primitive Q N) + #E := by
  have sub : primitive P N ⊆ primitive Q N ∪ E := by
    rintro ⟨x,y⟩ hz
    rw [mem_union]
    by_cases he : (x,y) ∈ E
    · exact Or.inr he
    left
    rw [primitive, mem_filter, mem_lattice] at hz ⊢
    obtain ⟨⟨hx, hy, hp⟩, hcop⟩ := hz
    exact ⟨⟨hx, hy, h x (mem_Icc.mpr hx) y (mem_Icc.mpr hy) he hcop hp⟩, hcop⟩
  exact (card_le_card sub).trans (card_union_le _ _)

theorem perturb {P Q : ℕ → ℕ → Prop} {a b c d K : ℕ} (ha : 0<a) (hb : 0<b)
    (h : ∀ x ≥ K, ∀ y ≥ K, (c*x + K ≤ b*y ∨ b*y + K < c*x) →
      (a*y + K ≤ d*x ∨ d*x + K < a*y) → Nat.Coprime x y → (P x y ↔ Q x y))
    (N : ℕ) :
    |((primitive P N).card : ℝ) - ((primitive Q N).card : ℝ)| ≤ (6*(K:ℝ)+2)*N := by
  let X := Icc 1 K ×ˢ Icc 1 N
  let Y := Icc 1 N ×ˢ Icc 1 K
  let S := lattice (band b c K) N
  let T := lattice (band a d K) N
  let E := (X ∪ Y) ∪ (S ∪ T)
  have he : #E ≤ (6*K+2)*N := by
    have hx : #X = K*N := by simp [X, Nat.card_Icc]
    have hy : #Y = N*K := by simp [Y, Nat.card_Icc]
    calc
      #E ≤ #(X ∪ Y) + #(S ∪ T) := card_union_le _ _
      _ ≤ (#X + #Y) + (#S + #T) := Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
      _ ≤ (K*N + N*K) + (N*(2*K+1) + N*(2*K+1)) :=
        Nat.add_le_add (by rw [hx, hy]) (Nat.add_le_add (band_card hb c K N) (band_card ha d K N))
      _ = _ := by ring
  have hx : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → Nat.Coprime x y →
      (P x y ↔ Q x y) := by
    intro x hx y hy hn hcop
    have hxi := mem_Icc.mp hx
    have hyi := mem_Icc.mp hy
    have nx : x ∉ Icc 1 K := fun hz =>
      hn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_product.mpr ⟨hz, hy⟩)))))
    have ny : y ∉ Icc 1 K := fun hz =>
      hn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_product.mpr ⟨hx, hz⟩)))))
    have ns : ¬ band b c K x y := fun hz =>
      hn (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        ((mem_lattice ..).mpr ⟨hxi, hyi, hz⟩)))))
    have nt : ¬ band a d K x y := fun hz =>
      hn (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
        ((mem_lattice ..).mpr ⟨hxi, hyi, hz⟩)))))
    rw [mem_Icc] at nx ny
    unfold band at ns nt
    exact h x (by omega) y (by omega) (by omega) (by omega) hcop
  have hp : #(primitive P N) ≤ #(primitive Q N) + (6*K+2)*N :=
    (outside_card E (fun x h₁ y h₂ hn hc => (hx x h₁ y h₂ hn hc).mp)).trans
      (Nat.add_le_add (le_refl _) he)
  have hq : #(primitive Q N) ≤ #(primitive P N) + (6*K+2)*N :=
    (outside_card E (fun x h₁ y h₂ hn hc => (hx x h₁ y h₂ hn hc).mpr)).trans
      (Nat.add_le_add (le_refl _) he)
  have hp' : (#(primitive P N) : ℝ) ≤ #(primitive Q N) + (6*(K:ℝ)+2)*N := by exact_mod_cast hp
  have hq' : (#(primitive Q N) : ℝ) ≤ #(primitive P N) + (6*(K:ℝ)+2)*N := by exact_mod_cast hq
  rw [abs_le]
  constructor <;> linarith

#print axioms Gluing.perturb

end Gluing
