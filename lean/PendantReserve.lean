import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! A small set meeting all red rows, or a blue alternating cycle. -/
namespace PendantReserve
variable {V : Type*}

/-- The following position in cyclic order. -/
def step {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

private theorem step_inj {n : ℕ} : Function.Injective (@step n) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  unfold step at e
  split at e <;> split at e <;> simp only at e <;> omega

private theorem shift_two {n : ℕ} (h : 3 ≤ n) (i : Fin n) :
    i ≠ step (step i) ∧ step i ≠ step (step i) := by
  have ne (a : Fin n) : a ≠ step a := by
    intro eq
    have e := congrArg Fin.val eq
    unfold step at e
    split at e <;> simp only at e <;> omega
  refine ⟨?_, ne (step i)⟩
  intro eq
  have spec (a : Fin n) :
      (step a).val = a.val + 1 ∨ (a.val + 1 = n ∧ (step a).val = 0) := by
    by_cases ha : a.val + 1 < n
    · left
      simp [step, ha]
    · right
      exact ⟨by omega, by simp [step, ha]⟩
  have h1 := spec i
  have h2 := spec (step i)
  have e := congrArg Fin.val eq
  omega

/-- Each vertex of B has at least one red neighbor in T. -/
def Hits (red : V → V → Prop) (T B : Finset V) : Prop :=
  ∀ y ∈ B, ∃ x ∈ T, red x y

/-- A simple alternating cycle in the complement of red on the cut A,B.
The two lists are indexed by the same cyclic order. -/
def BlueCycle (n : ℕ) (red : V → V → Prop) (A B : Finset V) : Prop :=
  ∃ x y : Fin n → V, Function.Injective x ∧ Function.Injective y ∧
    (∀ i, x i ∈ A ∧ y i ∈ B) ∧ (∀ i j, x i ≠ y j) ∧
    ∀ i, ¬red (x i) (y i) ∧ ¬red (x (step i)) (y i)

private theorem select_minimal (red : V → V → Prop) (A B : Finset V)
    (ha : Hits red A B) :
    ∃ T ⊆ A, Hits red T B ∧ ∀ x ∈ T, ∃ y ∈ B, red x y ∧ ∀ z ∈ T, red z y → z = x := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ x ∈ A, Hits red (A.erase x) B
    · obtain ⟨x,hx,h⟩ := h
      obtain ⟨T,ht,hr⟩ := ih (A.erase x) (Finset.erase_ssubset hx) h
      exact ⟨T, Finset.Subset.trans ht (Finset.erase_subset _ _), hr⟩
    refine ⟨A, Finset.Subset.refl _, ha, ?_⟩
    intro x hx
    have hbad : ¬ Hits red (A.erase x) B := fun f => h ⟨x,hx,f⟩
    unfold Hits at hbad
    push Not at hbad
    obtain ⟨y,hy,hn⟩ := hbad
    have onlyx (z : V) (hz : z ∈ A) (he : red z y) : z = x := by
      by_contra hne
      exact hn z (Finset.mem_erase.mpr ⟨hne, hz⟩) he
    obtain ⟨w,hw,he⟩ := ha y hy
    exact ⟨y,hy,onlyx w hw he ▸ he,onlyx⟩

/-- In the absence of a blue cycle on n rows, fewer than n vertices of A
suffice to reserve an external red neighbor for every member of B. -/
theorem reserve {n : ℕ} (hn : 3 ≤ n) {red : V → V → Prop} {A B : Finset V}
    (sep : ∀ x ∈ A, x ∉ B) (ha : Hits red A B) (no : ¬ BlueCycle n red A B) :
    ∃ T ⊆ A, T.card < n ∧ Hits red T B := by
  classical
  obtain ⟨T,ht,hit,unique⟩ := select_minimal red A B ha
  refine ⟨T,ht,?_,hit⟩
  by_contra! big
  obtain ⟨x,hx⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin n) (s := T) (by simpa using big)
  have xt (i) : x i ∈ T := hx ⟨i,rfl⟩
  choose y hy using fun i => unique (x i) (xt i)
  have key (i j) (e : red (x i) (y j)) : i = j :=
    x.injective ((hy j).2.2 _ (xt i) e)
  have yinj : Function.Injective y := by
    intro i j he
    apply key i j
    rw [← he]
    exact (hy i).2.1
  apply no
  refine ⟨x,fun i => y (step (step i)),x.injective,
    yinj.comp (step_inj.comp step_inj),fun i => ⟨ht (xt i), (hy _).1⟩,?_,?_⟩
  · intro i j e
    apply sep (x i) (ht (xt i))
    rw [e]
    exact (hy _).1
  · intro i
    exact ⟨fun h => (shift_two hn i).1 (key _ _ h),
      fun h => (shift_two hn i).2 (key _ _ h)⟩

end PendantReserve
#print axioms PendantReserve.reserve
