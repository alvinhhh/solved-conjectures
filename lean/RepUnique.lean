import RepAverage

/-! A unique minimum sum need not be a componentwise minimum.
The fifteen voters are individually labelled, in two sets of sizes five and seven
and three distinguished positions. Weights are independent variables. -/

namespace MinRep
open Finset

structure Ballot where
  quota : ℕ
  a : Fin 5 → ℕ
  b : Fin 7 → ℕ
  u : ℕ
  v : ℕ
  z : ℕ

def total (w : Ballot) : ℕ :=
  (∑ i, w.a i) + (∑ j, w.b j) + w.u + w.v + w.z

def wins (w : Ballot) (S : Finset (Fin 5)) (T : Finset (Fin 7)) (i j k : Bool) : Prop :=
  w.quota ≤ (∑ x ∈ S, w.a x) + (∑ y ∈ T, w.b y) +
    (if i then w.u else 0) + (if j then w.v else 0) + (if k then w.z else 0)

def first : Ballot := ⟨35, fun _ => 7, fun _ => 5, 16, 16, 19⟩
def second : Ballot := ⟨35, fun _ => 7, fun _ => 5, 17, 17, 18⟩

def sameGame (w : Ballot) : Prop := ∀ S T i j k, wins first S T i j k ↔ wins w S T i j k

def below (w w' : Ballot) : Prop :=
  (∀ i, w.a i ≤ w'.a i) ∧ (∀ j, w.b j ≤ w'.b j) ∧ w.u ≤ w'.u ∧ w.v ≤ w'.v ∧ w.z ≤ w'.z

theorem second_represents : sameGame second := by
  intro S T i j k
  have gap (d : ℕ) (hd : d = 16 ∨ d = 18) : S.card * 7 + T.card * 5 ≠ d := by
    by_cases h : S.card + T.card = 3
    · omega
    · omega
  have h16 := gap 16 (.inl rfl)
  have h18 := gap 18 (.inr rfl)
  have leastLight : S.card * 7 + T.card * 5 = 0 ∨ 5 ≤ S.card * 7 + T.card * 5 := by
    by_cases hx : S.card + T.card = 0 <;> omega
  cases i <;> cases j <;> cases k <;>
    simp only [wins, first, second, sum_const, Nat.nsmul_eq_mul, Bool.false_eq_true,
      ↓reduceIte] <;> omega

private theorem rigid (w : Ballot) (h : sameGame w) (hle : total w ≤ 121) :
    w = first := by
  obtain ⟨S, s, topS, eqS⟩ := heaviest w.a 2 (by decide) (by decide)
  obtain ⟨T, t, topT, eqT⟩ := heaviest w.b 4 (by decide) (by decide)
  obtain ⟨U, u, botU⟩ := lightest w.a 2 (by decide) (by decide)
  obtain ⟨V, v, botV⟩ := lightest w.b 1 (by decide) (by decide)
  have ha := (h univ ∅ false false false).mp (by simp [wins, first])
  have hb := (h ∅ univ false false false).mp (by simp [wins, first])
  have hz := (h ∅ ∅ true false true).mp (by simp [wins, first])
  have hz' := (h ∅ ∅ false true true).mp (by simp [wins, first])
  have hu := (h U V true false false).mp (by simp [wins, first, u, v])
  have hv := (h U V false true false).mp (by simp [wins, first, u, v])
  have hl : ¬ wins w S T false false false := by
    rw [← h]
    simp [wins, first, s, t]
  simp [wins] at ha hb hz hz' hu hv hl
  unfold total at hle
  have hq : 35 ≤ w.quota := by omega
  have a35 : (∑ i, w.a i) = 35 := by omega
  have b35 : (∑ i, w.b i) = 35 := by omega
  have q35 : w.quota = 35 := by omega
  have ea := eqS (by omega)
  have eb := eqT (by omega)
  have a7 : w.a = (fun _ => 7) := by
    funext i
    have sum : (∑ j, w.a j) = 5 * w.a i := by
      calc
        _ = ∑ _j : Fin 5, w.a i := Finset.sum_congr rfl (fun j _ => ea j i)
        _ = _ := by simp
    omega
  have b5 : w.b = (fun _ => 5) := by
    funext i
    have sum : (∑ j, w.b j) = 7 * w.b i := by
      calc
        _ = ∑ _j : Fin 7, w.b i := Finset.sum_congr rfl (fun j _ => eb j i)
        _ = _ := by simp
    omega
  have u16 : w.u = 16 := by omega
  have v16 : w.v = 16 := by omega
  have z19 : w.z = 19 := by omega
  calc
    w = ⟨w.quota, w.a, w.b, w.u, w.v, w.z⟩ := rfl
    _ = first := by rw [q35, a7, b5, u16, v16, z19]; rfl

theorem unique_sum_no_least :
    sameGame first ∧ total first = 121 ∧
    (∀ w, sameGame w → 121 ≤ total w ∧ (total w = 121 → w = first)) ∧
    ¬ ∃ w, sameGame w ∧ ∀ w', sameGame w' → below w w' := by
  have hfirst : sameGame first := fun _ _ _ _ _ => Iff.rfl
  have ht : total first = 121 := by simp [first, total]
  refine ⟨hfirst, ht, ?_, ?_⟩
  · intro w h
    by_cases hle : total w ≤ 121
    · have he := rigid w h hle
      exact ⟨by rw [he, ht], fun _ => he⟩
    · omega
  · rintro ⟨w, h, least⟩
    obtain ⟨a, b, u, v, z⟩ := least first hfirst
    have hle : total w ≤ 121 := by
      rw [← ht]
      unfold total
      have h₁ : (∑ i, w.a i) ≤ ∑ i, first.a i := sum_le_sum fun i _ => a i
      have h₂ : (∑ i, w.b i) ≤ ∑ i, first.b i := sum_le_sum fun i _ => b i
      omega
    have hz := (least second second_represents).2.2.2.2
    rw [rigid w h hle] at hz
    exact (by decide : ¬ first.z ≤ second.z) hz

end MinRep

#print axioms MinRep.second_represents
#print axioms MinRep.unique_sum_no_least

#print axioms MinRep.Ballot
#print axioms MinRep.total
#print axioms MinRep.wins
#print axioms MinRep.first
#print axioms MinRep.second
#print axioms MinRep.sameGame
#print axioms MinRep.below
