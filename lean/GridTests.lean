import GridBase

namespace Grid
variable {w h n : ℕ}

/-- At one optional boundary t, exchange the right label of row t with
the left label of row t+1. Taking t=h leaves all rows paired. -/
def L (t i : ℕ) := 2*i - (if i = t+1 then 1 else 0)
def R (t i : ℕ) := 2*i+1 + (if i = t then 1 else 0)

def entry (h c t x i : ℕ) :=
  if x = c then c*h + L t i
  else if x = c+1 then c*h + R t i
  else x*h+i

lemma between {c t x i : ℕ} (hi : i < h) (ht : t+1 < h ∨ t = h) :
    (if x = c+1 then c else x)*h ≤ entry h c t x i ∧
    entry h c t x i < (if x = c then c+2 else x+1)*h := by
  unfold entry L R
  by_cases hx : x = c
  · subst x
    simp [Nat.add_mul, Nat.two_mul]
    split_ifs <;> omega
  by_cases hy : x = c+1
  · subst x
    simp [Nat.add_mul, Nat.two_mul]
    split_ifs <;> omega
  simp [hx,hy,Nat.add_mul]
  omega

lemma separated {c t x y i j : ℕ} (hi : i < h) (hj : j < h) (ht : t+1 < h ∨ t = h)
    (xy : x < y) (hne : x ≠ c ∨ y ≠ c+1) :
    entry h c t x i < entry h c t y j := by
  have hs : (if x = c then c+2 else x+1) ≤ (if y = c+1 then c else y) := by
    split_ifs <;> omega
  exact lt_of_lt_of_le (between hi ht).2
    ((Nat.mul_le_mul_right h hs).trans (between hj ht).1)

lemma special (h c t i j : ℕ) :
    entry h c t c i ≠ entry h c t (c+1) j := by
  simp only [entry, ite_true, Nat.succ_ne_self, ite_false, L, R]
  split_ifs <;> omega

lemma col_mono (h c t x : ℕ) : StrictMono (entry h c t x) := by
  intro i j ij
  unfold entry L R
  split_ifs <;> omega

lemma distinct {c t x y i j : ℕ} (hi : i < h) (hj : j < h) (ht : t+1 < h ∨ t = h)
    (xy : x < y) : entry h c t x i ≠ entry h c t y j := by
  by_cases e : x = c ∧ y = c+1
  · obtain ⟨rfl,rfl⟩ := e
    exact special _ _ _ _ _
  exact (separated hi hj ht xy (by omega)).ne

lemma test_layout (size : n = w*h) {c t : ℕ} (hc : c+1 < w) (ht : t+1 < h ∨ t = h) :
    ∃ A : Layout w h n, Stable (ident n) A ∧
      ∀ (x : Fin w) (i : Fin h), (A (x,i)).val = entry h c t x i := by
  have bd (x : Fin w) (i : Fin h) : entry h c t x i < n := by
    rw [size]
    apply lt_of_lt_of_le (between i.isLt ht).2
    apply Nat.mul_le_mul_right
    split <;> omega
  let f : Fin w × Fin h → Fin n := fun z => ⟨entry h c t z.1 z.2,bd _ _⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    have ee : entry h c t x i = entry h c t y j := congrArg Fin.val e
    rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact (distinct i.isLt j.isLt ht lt ee).elim
    · have ex := Fin.ext eq
      subst y
      exact Prod.ext rfl (Fin.ext ((col_mono h c t x).injective ee))
    · exact (distinct j.isLt i.isLt ht gt ee.symm).elim
  let A := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [size]⟩)
  refine ⟨A, ⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro i x y xy
    change entry h c t x i < entry h c t y i
    by_cases e : x.val = c ∧ y.val = c+1
    · rw [e.1,e.2]
      unfold entry L R
      split_ifs <;> omega
    exact separated i.isLt i.isLt ht xy (by omega)
  · intro x i j ij
    exact col_mono h c t x ij

/-- Natural indexing for comparisons. Outside the grid the value is unused. -/
def rank (p : Points n) (i : ℕ) := if hi : i < n then (p ⟨i,hi⟩).val else 0
@[simp] lemma rank_val (p : Points n) (i : Fin n) : rank p i.val = (p i).val :=
  by simp [rank]

lemma rank_ne (p : Points n) {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    rank p i ≠ rank p j := by
  simp only [rank, hi, hj, dite_true]
  exact fun e => hne (congrArg Fin.val (p.injective (Fin.ext e)))

/-- The only possible nontrivial matching interchanges the two rows
straddling the unbalanced cut. -/
lemma local_cut {t : ℕ} {σ : Points h} (hs : ∀ i : Fin h, L t i < R t (σ i)) (i : Fin h) :
    (σ i).val = i.val ∨ ((σ i).val = t ∧ i.val = t+1) ∨
      ((σ i).val = t+1 ∧ i.val = t) := by
  have H (k : ℕ) (hk : k ≠ t+1) : (k ≤ (σ i).val ↔ k ≤ i.val) := by
    apply cut σ (fun j => k ≤ j.val)
    intro j hj
    have a := hs j
    unfold L R at a
    split_ifs at a <;> omega
  have a := H i.val
  have b := H (i.val+1)
  have d := H t
  have e := H (t+2)
  omega

theorem test_matching {p : Points n} (m : Maximal w h p) (size : n = w*h)
    {c t : ℕ} (hc : c+1 < w) (ht : t+1 < h ∨ t = h) :
    ∃ σ : Points h,
      (∀ i, (σ i).val = i.val ∨ ((σ i).val = t ∧ i.val = t+1) ∨
        ((σ i).val = t+1 ∧ i.val = t)) ∧
      ∀ i j : Fin h, rank p (c*h + L t i) < rank p (c*h + L t j) ↔
        rank p (c*h + R t (σ i)) < rank p (c*h + R t (σ j)) := by
  obtain ⟨A,a,ha⟩ := test_layout size hc ht
  let x : Fin w := ⟨c,by omega⟩
  let y : Fin w := ⟨c+1,hc⟩
  have ex (i : Fin h) : (A (x,i)).val = c*h + L t i := by simp [ha,entry,x]
  have ey (i : Fin h) : (A (y,i)).val = c*h + R t i := by simp [ha,entry,y]
  obtain ⟨σ,s,e⟩ := matching m a (show x < y from Nat.lt_succ_self _)
  refine ⟨σ, local_cut (fun i => ?_), fun i j => ?_⟩
  · have z := Fin.lt_def.mp (s i)
    rw [ex,ey] at z
    omega
  · rw [← ex, ← ex, ← ey, ← ey, rank_val, rank_val, rank_val, rank_val]
    exact e i j

end Grid
