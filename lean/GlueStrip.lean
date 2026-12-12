import GlueExtremes

/-! The two lines c*x = b*y and a*y = d*x, with bounded additive
errors in their integer equations, control the union of the length sets. -/

namespace Gluing
variable {A B : AddSubmonoid ℕ} {S T : Set ℕ} {a b c d D x y K J : ℕ}

private theorem union_bounds (hs : BoundedGaps S D) (ht : BoundedGaps T D)
    (hst : ∃ i ∈ S, ∃ j ∈ T, i ≤ j) (hts : ∃ i ∈ T, ∃ j ∈ S, i ≤ j) :
    BoundedGaps (S ∪ T) D := by
  rintro d ⟨p, hp, hq, hd, hg⟩
  by_contra h
  have hlt : D < d := by omega
  have left : ∀ i ∈ S, ∀ j ∈ S, i ≤ p ↔ j ≤ p :=
    fun _ hi _ hj => hs.cut_iff (fun _ hz => Or.inl hz) hg hlt hi hj
  have right : ∀ i ∈ T, ∀ j ∈ T, i ≤ p ↔ j ≤ p :=
    fun _ hi _ hj => ht.cut_iff (fun _ hz => Or.inr hz) hg hlt hi hj
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have := (left _ hp _ hq).mp le_rfl
    omega
  · obtain ⟨i, hi, j, hj, hij⟩ := hts
    have hjp := (left _ hp _ hj).mp le_rfl
    have := (right _ hi _ hq).mp (hij.trans hjp)
    omega
  · obtain ⟨i, hi, j, hj, hij⟩ := hst
    have hjp := (right _ hp _ hj).mp le_rfl
    have := (left _ hi _ hq).mp (hij.trans hjp)
    omega
  · have := (right _ hp _ hq).mp le_rfl
    omega

private theorem reach (hs : (L A x).Nonempty) (ht : (L B y).Nonempty)
    (hu : BoundedGaps (L A x ∪ L B y) D) : ∃ i ∈ L A x, ∃ j ∈ L B y, i ≤ j+D := by
  classical
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq⟩ := ht
  let m := Nat.findGreatest (fun z => z ∈ L B y) y
  have hm : m ∈ L B y := Nat.findGreatest_spec (L_info hq).2 hq
  have hmax : ∀ z ∈ L B y, z ≤ m := fun _ hz => Nat.le_findGreatest (L_info hz).2 hz
  by_contra hn
  have hgap : ∀ z ∈ L A x ∪ L B y, m < z → m+(D+1) ≤ z := by
    rintro z (hz | hz) hgt
    · by_contra he
      exact hn ⟨z, hz, m, hm, by omega⟩
    · exact (Nat.not_le.mpr hgt (hmax z hz)).elim
  have hp' : p ≤ m := (hu.cut_iff (fun _ hz => hz) hgap (by omega)
    (Or.inr hm) (Or.inl hp)).mp le_rfl
  exact hn ⟨p, hp, m, hm, by omega⟩

private theorem inner_line (hb : 0 < b) (hc : 0 < c)
    (hx : ∃ i ∈ L A x, b*i ≤ x+K) (hy : ∃ j ∈ L B y, y ≤ c*j+J)
    (hl : c*x + (c*K + b*J) ≤ b*y) :
    ∃ i ∈ L A x, ∃ j ∈ L B y, i ≤ j := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hy
  have hu := Nat.mul_le_mul_left c hi'
  have hv := Nat.mul_le_mul_left b hj'
  rw [Nat.mul_left_comm c b, Nat.mul_add] at hu
  rw [Nat.mul_add] at hv
  exact ⟨i, hi, j, hj, Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (by omega : b*(c*i) ≤ b*(c*j)) hb) hc⟩

private theorem outer_line (ea : Extremes A a b) (eb : Extremes B c d)
    (hx : (L A x).Nonempty) (hy : (L B y).Nonempty)
    (hu : BoundedGaps (L A x ∪ L B y) D) : c*x ≤ b*y + b*(c*D) := by
  obtain ⟨i, hi, j, hj, hij⟩ := reach hx hy hu
  have h₁ := Nat.mul_le_mul_left c (ea.at_length hi).2
  rw [Nat.mul_left_comm c b] at h₁
  have h₂ := Nat.mul_le_mul_left b (Nat.mul_le_mul_left c hij)
  rw [Nat.mul_add c, Nat.mul_add b] at h₂
  have h₃ := Nat.mul_le_mul_left b (eb.at_length hj).1
  omega

theorem strip (hA : Cof A) (hB : Cof B)
    (ea : Extremes A a b) (eb : Extremes B c d)
    (hDA : Bounds A D) (hDB : Bounds B D) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K,
      (c*x + K ≤ b*y → a*y + K ≤ d*x → BoundedGaps (L A x ∪ L B y) D) ∧
      (BoundedGaps (L A x ∪ L B y) D → c*x ≤ b*y + K ∧ a*y ≤ d*x + K) := by
  obtain ⟨I, hI⟩ := ea.lengths hA
  obtain ⟨J, hJ⟩ := eb.lengths hB
  refine ⟨I+J+(c*I+b*J)+(a*J+d*I)+b*(c*D)+d*(a*D), ?_⟩
  intro x hx y hy
  obtain ⟨_, hx₁, hx₂⟩ := hI x (by omega)
  obtain ⟨_, hy₁, hy₂⟩ := hJ y (by omega)
  constructor
  · intro hl hu
    exact union_bounds (hDA x) (hDB y)
      (inner_line ea.2.1.1 eb.1.1 hx₁ hy₂ (by omega))
      (inner_line eb.2.1.1 ea.1.1 hy₁ hx₂ (by omega))
  · intro hu
    obtain ⟨i, hi, _⟩ := hx₁
    obtain ⟨j, hj, _⟩ := hy₁
    have hl := outer_line ea eb ⟨i, hi⟩ ⟨j, hj⟩ hu
    rw [Set.union_comm] at hu
    have hr := outer_line eb ea ⟨j, hj⟩ ⟨i, hi⟩ hu
    omega

#print axioms Gluing.strip

end Gluing
