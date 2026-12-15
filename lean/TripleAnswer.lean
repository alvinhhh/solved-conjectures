import TripleSmall

/-! An exact component decomposition with unbounded component count. -/
namespace TripleSpectrum

def lower (p i : ℕ) := if i = 0 then 1 else 2+(p+1)*i

def upper (p i : ℕ) := p+1+p*i

/-- A union of n nonempty integer intervals in increasing order with a
missing integer between successive intervals. -/
def Components (b z n : ℕ) (lo hi : ℕ → ℕ) : Prop :=
  (∀ i, i < n → 1 ≤ lo i ∧ lo i ≤ hi i) ∧
  (∀ i, i+1 < n → hi i + 1 < lo (i+1)) ∧
  (∀ d, Delta b z d ↔ ∃ i, i < n ∧ lo i ≤ d ∧ d ≤ hi i)

variable {p d : ℕ}

private theorem reindex {h i : ℕ} (hi : i+1+h = p) :
    middle p = p*h + upper p i ∧ upper p i = (2+(p+1)*i)+h := by
  unfold middle upper
  constructor <;> nlinarith only [hi,congrArg (p * ·) hi]

theorem spectrum (hp : 3 ≤ p) (d : ℕ) :
    Delta (middle p) (last p) d ↔ ∃ i, i < p-1 ∧ lower p i ≤ d ∧ d ≤ upper p i := by
  have a := small_valid hp
  by_cases hd : d ≤ p
  · constructor
    · rintro ⟨_,pos,_⟩
      exact ⟨0,by omega,by simp [lower];omega,by simp [upper];omega⟩
    · rintro ⟨i,_,lo,_⟩
      have pos : 1 ≤ d := by unfold lower at lo;split at lo <;> omega
      exact short_all hp pos hd
  have hb : middle p < d+p*p := by unfold middle;omega
  rw [high a (by omega) hb]
  constructor
  · rintro ⟨h,pos,hs,le,ge⟩
    let i := p-1-h
    obtain ⟨e,f⟩ := reindex (p := p) (i := i) (h := h) (by unfold i;omega)
    refine ⟨i,by unfold i;omega,?_,by omega⟩
    unfold lower
    split <;> omega
  · rintro ⟨i,lt,lo,hi⟩
    let h := p-1-i
    obtain ⟨e,f⟩ := reindex (p := p) (i := i) (h := h) (by unfold h;omega)
    refine ⟨h,by unfold h;omega,by unfold h;omega,by omega,?_⟩
    unfold lower at lo
    split at lo
    · subst i
      simp only [Nat.mul_zero] at f
      omega
    · omega

theorem decomposition (hp : 3 ≤ p) :
    Minimal (middle p) (last p) ∧
    Components (middle p) (last p) (p-1) (lower p) (upper p) := by
  refine ⟨minimal (small_valid hp),?_,?_,spectrum hp⟩
  · intro i hi
    unfold lower upper
    rw [Nat.add_mul, Nat.one_mul]
    split <;> omega
  · intro i _
    simp only [upper,lower,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

/-- Every positive count occurs at multiplicity and embedding dimension three. -/
theorem arbitrary_components (n : ℕ) (hn : 1 ≤ n) :
    ∃ b z lo hi, Minimal b z ∧ Components b z n lo hi := by
  by_cases hn' : n = 1
  · subst n
    refine ⟨4,5,fun _ => 1,fun _ => 3,small_minimal,fun _ _ => ⟨le_rfl,Nat.succ_le_succ (Nat.zero_le 2)⟩,
      fun _ _ => by omega,fun d => ?_⟩
    rw [connected_example]
    exact ⟨fun t => ⟨0,by omega,t⟩,fun ⟨_,_,t⟩ => t⟩
  have h := decomposition (p := n+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact ⟨_,_,_,_,h⟩

end TripleSpectrum
