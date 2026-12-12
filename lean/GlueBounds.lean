import GlueFibres
import Mathlib.Data.Nat.Find

/-! A pair of decompositions of the same degree can be joined by exchanges of
x for y. Each exchange supplies a translate of the entire fibre at xy. -/

namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y n u v s t D a b c d r k : ℕ} {S T : Set ℕ}

theorem Valid.moves (h : Valid A B x y) (he : y*u + x*v = y*s + x*t) (hu : u ≤ s) :
    ∃ k, s = u + k*x ∧ v = t + k*y := by
  have hle := Nat.mul_le_mul_left y hu
  have hvt : t ≤ v := Nat.le_of_mul_le_mul_left (by omega) h.xp
  have hq : y*(s-u) = y*0 + x*(v-t) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_zero, Nat.zero_add, Nat.mul_sub_left_distrib]
    omega
  obtain ⟨k, hk, hk'⟩ := h.split hq
  exact ⟨k, by omega, by omega⟩

theorem Valid.translate (h : Valid A B x y) (ha : a ∈ L A u) (hb : b ∈ L B v)
    (he : n = y*u + x*(v+y)) :
    ∀ z ∈ L A x ∪ L B y, (a+b)+z ∈ L (glue A B x y) n := by
  intro z hz
  rw [← h.cross] at hz
  rw [he, Nat.mul_add, ← Nat.add_assoc]
  exact L_add (h.join ha hb) hz

private theorem Valid.two (h : Valid A B x y) (hu : u ∈ A) (ht : t ∈ B)
    (he : y*u + x*v = y*s + x*t) (hus : u < s) :
    ∃ r, ∀ z ∈ L A x ∪ L B y, r+z ∈ L (glue A B x y) (y*u+x*v) := by
  obtain ⟨k, hk, hk'⟩ := h.moves he hus.le
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    obtain ⟨a, ha⟩ := L_nonempty_iff.mpr hu
    obtain ⟨b, hb⟩ := L_nonempty_iff.mpr (B.add_mem ht (mul_mem k h.ym))
    exact ⟨a+b, h.translate ha hb (by rw [hk', Nat.succ_mul, Nat.add_assoc t])⟩

theorem Valid.blocks (h : Valid A B x y) (hn : (L (glue A B x y) n).Nonempty) :
    (∃ u v, (L A u).Nonempty ∧ (L B v).Nonempty ∧
      L (glue A B x y) n = plus (L A u) (L B v)) ∨
      ∃ r, ∀ z ∈ L A x ∪ L B y, r+z ∈ L (glue A B x y) n := by
  obtain ⟨u, hu, v, hv, rfl⟩ := L_nonempty_iff.mp hn
  by_cases ht : ∃ r, ∀ z ∈ L A x ∪ L B y, r+z ∈ L (glue A B x y) (y*u+x*v)
  · exact Or.inr ht
  left
  refine ⟨u, v, L_nonempty_iff.mpr hu, L_nonempty_iff.mpr hv, ?_⟩
  ext l
  rw [h.fibre]
  refine ⟨?_, fun hl => ⟨u, v, rfl, hl⟩⟩
  rintro ⟨s, t, he, hl⟩
  obtain ⟨a, ha, b, hb, _⟩ := id hl
  rcases lt_trichotomy u s with hus | rfl | hus
  · exact (ht (h.two hu (L_info hb).1 he hus)).elim
  · have hvt : v = t := Nat.mul_left_cancel h.xp (Nat.add_left_cancel he)
    rwa [hvt]
  · apply False.elim
    apply ht
    rw [he]
    exact h.two (L_info ha).1 hv he.symm hus

/-- A set with bounded gaps embedded by translation cannot cross a larger gap. -/
theorem BoundedGaps.cut (hs : BoundedGaps S D)
    (hsub : ∀ z ∈ S, r+z ∈ T) (hgap : ∀ z ∈ T, c < z → c+d ≤ z)
    (hlt : D < d) (ha : a ∈ S) (hb : b ∈ S) (hc : r+a ≤ c) : r+b ≤ c := by
  classical
  by_contra hnot
  have hex : ∃ z, z ∈ S ∧ c < r+z := ⟨b, hb, by omega⟩
  let q := Nat.find hex
  obtain ⟨hq, hcq⟩ : q ∈ S ∧ c < r+q := Nat.find_spec hex
  let p := Nat.findGreatest (fun z => z ∈ S) (c-r)
  have hp : p ∈ S := Nat.findGreatest_spec (by omega : a ≤ c-r) ha
  have hpc : p ≤ c-r := Nat.findGreatest_le _
  have hg : Gap S (q-p) := by
    refine ⟨p, hp, by rwa [Nat.add_sub_of_le (show p ≤ q by omega)], by omega, ?_⟩
    intro z hz hzp
    have hzc : c < r+z := by
      by_contra h'
      have : z ≤ p := Nat.le_findGreatest (by omega : z ≤ c-r) hz
      omega
    have : q ≤ z := Nat.find_min' hex ⟨hz, hzc⟩
    omega
  have := hs _ hg
  have := hgap _ (hsub q hq) hcq
  omega
theorem BoundedGaps.cut_iff (hs : BoundedGaps S D)
    (hsub : ∀ z ∈ S, z ∈ T) (hgap : ∀ z ∈ T, c < z → c+d ≤ z)
    (hlt : D < d) (ha : a ∈ S) (hb : b ∈ S) : a ≤ c ↔ b ≤ c := by
  have h : ∀ z ∈ S, 0+z ∈ T := by simpa using hsub
  simpa using (show 0+a ≤ c ↔ 0+b ≤ c from
    ⟨hs.cut h hgap hlt ha hb, hs.cut h hgap hlt hb ha⟩)

theorem BoundedGaps.plus_bound (ha : BoundedGaps S D) (hb : BoundedGaps T D) :
    BoundedGaps (plus S T) D := by
  rintro d ⟨c, ⟨p, hp, q, hq, he⟩, ⟨s, hs, t, ht, he'⟩, hd, hgap⟩
  by_contra h
  have hlt : D < d := by omega
  have h₁ : ∀ z ∈ S, q+z ∈ plus S T :=
    fun z hz => ⟨z, hz, q, hq, Nat.add_comm _ _⟩
  have h₂ : ∀ z ∈ T, s+z ∈ plus S T := fun z hz => ⟨s, hs, z, hz, rfl⟩
  have hsq := ha.cut h₁ hgap hlt hp hs (by omega)
  have hst := hb.cut h₂ hgap hlt hq ht (by omega)
  omega

private theorem Valid.travel (h : Valid A B x y)
    (ha : ∀ m, BoundedGaps (L A m) D) (hb : ∀ m, BoundedGaps (L B m) D)
    (hc : BoundedGaps (L A x ∪ L B y) D)
    (hgap : ∀ z ∈ L (glue A B x y) n, c < z → c+d ≤ z)
    (hlt : D < d) (he : n = y*u + x*(v+k*y))
    (hp : a ∈ plus (L A u) (L B (v+k*y)))
    (hq : b ∈ plus (L A (u+k*x)) (L B v)) : a ≤ c ↔ b ≤ c := by
  have block : ∀ {i j p q}, n = y*i+x*j → p ∈ plus (L A i) (L B j) →
      q ∈ plus (L A i) (L B j) → (p ≤ c ↔ q ≤ c) := by
    intro i j p q hn
    exact ((ha i).plus_bound (hb j)).cut_iff
      (fun z hz => h.fibre.mpr ⟨i, j, hn, hz⟩) hgap hlt
  induction k generalizing u a with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at he hp hq
    exact block he hp hq
  | succ k ih =>
    have hky : v + (k+1)*y = v+k*y+y := by rw [Nat.succ_mul, Nat.add_assoc]
    have hkx : u + (k+1)*x = u+x+k*x := by rw [Nat.succ_mul]; omega
    rw [hky] at he hp
    rw [hkx] at hq
    obtain ⟨i, hi⟩ : (L A u).Nonempty := by
      obtain ⟨i, hi, _⟩ := id hp
      exact ⟨i, hi⟩
    obtain ⟨j, hj⟩ : (L B (v+k*y)).Nonempty := by
      obtain ⟨_, _, j, hj, _⟩ := id hq
      exact L_nonempty_iff.mpr (B.add_mem (L_info hj).1 (mul_mem k h.ym))
    obtain ⟨p, hpx⟩ := L_nonempty_iff.mpr h.xm
    obtain ⟨q, hqy⟩ := L_nonempty_iff.mpr h.ym
    have ht := h.translate hi hj he
    have hcross : (i+j)+q ≤ c ↔ (i+j)+p ≤ c :=
      ⟨hc.cut ht hgap hlt (Or.inr hqy) (Or.inl hpx),
       hc.cut ht hgap hlt (Or.inl hpx) (Or.inr hqy)⟩
    have hx : n = y*(u+x) + x*(v+k*y) := by
      rw [he, Nat.mul_add x (v+k*y), Nat.mul_add y u, Nat.mul_comm y x]
      omega
    exact (block (q := i+j+q) he hp ⟨i, hi, j+q, L_add hj hqy, Nat.add_assoc i j q⟩).trans
      (hcross.trans (ih hx ⟨i+p, L_add hi hpx, j, hj, by omega⟩ hq))

theorem Valid.bound (h : Valid A B x y)
    (ha : ∀ n, BoundedGaps (L A n) D) (hb : ∀ n, BoundedGaps (L B n) D)
    (hc : BoundedGaps (L A x ∪ L B y) D) :
    ∀ n, BoundedGaps (L (glue A B x y) n) D := by
  rintro n d ⟨c, hl, hr, hd, hgap⟩
  by_contra hn
  have hlt : D < d := by omega
  obtain ⟨u, v, he, hp⟩ := h.fibre.mp hl
  obtain ⟨s, t, hf, hq⟩ := h.fibre.mp hr
  rcases le_total u s with hu | hu
  · obtain ⟨k, rfl, rfl⟩ := h.moves (he.symm.trans hf) hu
    have := (h.travel ha hb hc hgap hlt he hp hq).mp (le_refl c)
    omega
  · obtain ⟨k, rfl, rfl⟩ := h.moves (hf.symm.trans he) hu
    have := (h.travel ha hb hc hgap hlt hf hq hp).mpr (le_refl c)
    omega

#print axioms Gluing.Valid.blocks
#print axioms Gluing.BoundedGaps.plus_bound
#print axioms Gluing.Valid.bound

end Gluing
