import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

/-!
# The second tile in Krotov's Theorem 2 (arXiv:2207.00105v2)

The graph has coordinates (yᵢ if yᵢ₊₁ = 0, else 0) in the horizontal block.
We construct two disjoint spanning families of directions and lift them to
any list of columns covering the nonzero points, allowing arbitrary scalings.
-/

noncomputable section
open Classical

namespace KrotovTwo

variable {F : Type*} [Field F] {m : ℕ}

private abbrev Vect (F : Type*) (m : ℕ) := Fin m → F
private abbrev PairV (F : Type*) (m : ℕ) := Vect F m × Vect F m

private def cyclic (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split <;> omega⟩

private lemma cyclic_inj : Function.Injective (cyclic (m := m)) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [cyclic] at he
  apply Fin.ext
  split_ifs at he <;> omega

private lemma cyclic_ne (hm : 5 ≤ m) (i : Fin m) : cyclic i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp only [cyclic] at he
  split_ifs at he <;> omega

private def horizontal (y : Vect F m) : Vect F m :=
  fun i => if y (cyclic i) = 0 then y i else 0

/-- Krotov's tile V, with the last coordinate followed by the first. -/
def tileV (F : Type*) [Field F] (m : ℕ) : Set ((Fin m → F) × (Fin m → F)) :=
  Set.range fun y => (horizontal y, y)

theorem zero_mem_tileV : 0 ∈ tileV F m := by
  refine ⟨0, Prod.ext ?_ rfl⟩
  funext i
  simp [horizontal]

theorem smul_mem_tileV (a : F) (x : (Fin m → F) × (Fin m → F))
    (hx : x ∈ tileV F m) : a • x ∈ tileV F m := by
  obtain ⟨y, rfl⟩ := hx
  by_cases ha : a = 0
  · simpa [ha] using (zero_mem_tileV (F := F) (m := m))
  refine ⟨a • y, Prod.ext ?_ rfl⟩
  funext i
  simp [horizontal, ha, mul_ite]

/- On dense points normalize the vertical entry at p. On points with a
single zero we use the horizontal sum, since exactly one entry survives. -/
private def weight (p : Fin m) (z : PairV F m) : F :=
  if z.1 = 0 then z.2 p else ∑ i, z.1 i

private lemma weight_smul (p : Fin m) (a : F) (z : PairV F m) :
    weight p (a • z) = a * weight p z := by
  by_cases ha : a = 0
  · simp [ha, weight]
  simp [weight, ha, mul_ite, Finset.mul_sum]

/-- A normalized point whose vertical block equals c off at most two indices. -/
private def pattern (p : Fin m) (c : F) (z : PairV F m) : Prop :=
  weight p z = 1 ∧ ∃ i k : Fin m, ∀ l, l ≠ i → l ≠ k → z.2 l = c

variable {J : Type*}

private def block (p : Fin m) (M : J → PairV F m) (c : F) : Set J :=
  {j | ∃ a : F, pattern p c (a • M j)}

private lemma disjoint_blocks (hm : 5 ≤ m) (p : Fin m) (M : J → PairV F m)
    {c d : F} (hcd : c ≠ d) : Disjoint (block p M c) (block p M d) := by
  rw [Set.disjoint_left]
  rintro j ⟨a, ha, i, k, hc⟩ ⟨b, hb, u, v, hd⟩
  rw [weight_smul] at ha hb
  have hw : weight p (M j) ≠ 0 := by
    intro h
    simp [h] at ha
  have hab := mul_right_cancel₀ hw (ha.trans hb.symm)
  subst b
  have hcard : ({i,k,u,v} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h₁ := Finset.card_insert_le i ({k,u,v} : Finset (Fin m))
    have h₂ := Finset.card_insert_le k ({u,v} : Finset (Fin m))
    have h₃ := Finset.card_insert_le u ({v} : Finset (Fin m))
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact hcd ((hc l hl.1 hl.2.1).symm.trans (hd l hl.2.2.1 hl.2.2.2))

private def axis (i : Fin m) : Vect F m := fun j => if j = i then 1 else 0

variable {p : Fin m} {c d : F} {P : Submodule F (PairV F m)}

/-- Dense points with a fixed entry 1 at p yield every vertical vector. -/
private lemma vertical_mem (hc : c ≠ 0) (hd : d ≠ 0) (hdc : d ≠ c)
    (hin : ∀ z ∈ tileV F m, pattern p c z → z ∈ P) (y : Vect F m) :
    ((0, y) : PairV F m) ∈ P := by
  have dense (z : Vect F m) (hz : ∀ j, z j ≠ 0) (hp : z p = 1)
      (i : Fin m) (hi : ∀ j, j ≠ p → j ≠ i → z j = c) :
      ((0, z) : PairV F m) ∈ P := by
    have he : horizontal z = 0 := by
      funext j
      simp [horizontal, hz]
    exact hin _ ⟨z, Prod.ext he rfl⟩ ⟨by simpa [weight] using hp, p, i, hi⟩
  let base : Vect F m := fun j => if j = p then 1 else c
  have hbase (j) : base j ≠ 0 := by
    by_cases hj : j = p <;> simp [base, hj, hc]
  have hb := dense base hbase (by simp [base]) p (by intro j hj _; simp [base, hj])
  have haxis (i : Fin m) (hi : i ≠ p) : ((0, axis i) : PairV F m) ∈ P := by
    let z : Vect F m := fun j => if j = i then d else base j
    have hz : ∀ j, z j ≠ 0 := by
      intro j
      unfold z
      split
      · exact hd
      · exact hbase j
    have h := P.sub_mem (dense z hz (by simp [z, base, hi.symm]) i
      (by intro j hj hji; simp [z, base, hj, hji])) hb
    have he : z - base = (d - c) • axis i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [z, base, hi, axis]
      · simp [z, axis, hj]
    rw [Prod.mk_sub_mk, he, sub_zero] at h
    apply (P.smul_mem_iff (sub_ne_zero.mpr hdc)).mp
    simpa [Prod.smul_mk] using h
  let w := y - y p • base
  have hw : w p = 0 := by simp [w, base]
  have hsum : (∑ i, w i • (0, axis i) : PairV F m) = (0, w) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, axis, mul_ite]
  have hmem : ((0, w) : PairV F m) ∈ P := by
    rw [← hsum]
    apply P.sum_mem
    intro i _
    by_cases hi : i = p
    · simp [hi, hw]
    exact P.smul_mem _ (haxis i hi)
  simpa [w, Prod.smul_mk] using P.add_mem hmem (P.smul_mem (y p) hb)

/-- A zero at the successor of i leaves precisely the i-th axis. -/
private lemma hole_mem (hm : 5 ≤ m) (hc : c ≠ 0)
    (hin : ∀ z ∈ tileV F m, pattern p c z → z ∈ P)
    (hv : ∀ y : Vect F m, ((0, y) : PairV F m) ∈ P) (i : Fin m) :
    ((axis i, 0) : PairV F m) ∈ P := by
  let y : Vect F m := fun j => if j = cyclic i then 0 else if j = i then 1 else c
  have he : horizontal y = axis i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [horizontal, axis, y, (cyclic_ne hm i).symm]
    · have hn : y (cyclic j) ≠ 0 := by
        unfold y
        rw [ite_eq_right (cyclic_inj.ne hj)]
        split <;> simp [hc]
      simp [horizontal, axis, hn, hj]
  have ha : (axis i : Vect F m) ≠ 0 := by
    intro h
    simpa [axis] using congrFun h i
  have hz : pattern p c (axis i, y) := by
    refine ⟨?_, i, cyclic i, ?_⟩
    · simp [weight, ha]
      simp [axis]
    · intro j hj hk
      simp [y, hj, hk]
  have h := hin (axis i, y) ⟨y, Prod.ext he rfl⟩ hz
  simpa using P.sub_mem h (hv y)

private lemma pattern_spans (hm : 5 ≤ m) (hc : c ≠ 0) (hd : d ≠ 0) (hdc : d ≠ c)
    (hin : ∀ z ∈ tileV F m, pattern p c z → z ∈ P) : P = ⊤ := by
  have hv := vertical_mem hc hd hdc hin
  have hh := hole_mem hm hc hin hv
  rw [Submodule.eq_top_iff']
  rintro ⟨x, y⟩
  have hsum : (∑ i, x i • (axis i, 0) : PairV F m) = (x, 0) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, axis, mul_ite]
    · simp [Prod.snd_sum]
  have hx : ((x, 0) : PairV F m) ∈ P := by
    rw [← hsum]
    exact P.sum_mem fun i _ => P.smul_mem _ (hh i)
  simpa using P.add_mem hx (hv y)

private lemma block_spans (hm : 5 ≤ m) (hc : c ≠ 0) (hd : d ≠ 0) (hdc : d ≠ c)
    (p : Fin m) (M : J → PairV F m)
    (hM : ∀ x ∈ tileV F m, x ≠ 0 → ∃ j : J, ∃ a : F, x = a • M j) :
    Submodule.span F (M '' block p M c) = ⊤ := by
  apply pattern_spans (p := p) hm hc hd hdc
  intro z hz h
  have hn : z ≠ 0 := by
    intro he
    have hw := h.1
    simp [he, weight] at hw
  obtain ⟨j, a, rfl⟩ := hM z hz hn
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨j, ⟨a, h⟩, rfl⟩)

variable [Fintype F]

private lemma parameterV (hq : 4 ≤ Fintype.card F) : ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
  have hcard : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    have h := Finset.card_insert_le (0 : F) ({1} : Finset F)
    rw [Finset.card_singleton] at h
    omega
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨t, by simpa using ht⟩

theorem span_tileV (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m) :
    Submodule.span F (tileV F m) = ⊤ := by
  obtain ⟨t, ht, ht1⟩ := parameterV hq
  exact pattern_spans (p := ⟨0, by omega⟩) hm one_ne_zero ht ht1
    fun _ hz _ => Submodule.subset_span hz

/-- Any covering by scalar multiples of columns contains two disjoint
spanning subfamilies. Zero and repeated columns are allowed. -/
theorem twoBlocks_tileV (hq : 4 ≤ Fintype.card F) (hm : 5 ≤ m)
    {J : Type*} [Fintype J] (M : J → (Fin m → F) × (Fin m → F))
    (hM : ∀ x ∈ tileV F m, x ≠ 0 → ∃ j : J, ∃ a : F, x = a • M j) :
    ∃ A B : Set J, Disjoint A B ∧ Submodule.span F (M '' A) = ⊤ ∧
      Submodule.span F (M '' B) = ⊤ := by
  obtain ⟨t, ht, ht1⟩ := parameterV hq
  let p : Fin m := ⟨0, by omega⟩
  exact ⟨_, _, disjoint_blocks hm p M ht1.symm,
    block_spans hm one_ne_zero ht ht1 p M hM,
    block_spans hm ht one_ne_zero ht1.symm p M hM⟩

end KrotovTwo
