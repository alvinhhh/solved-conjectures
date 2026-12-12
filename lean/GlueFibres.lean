import Glue

namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y n m a b l u v : ℕ}

theorem L_add (ha : a ∈ L A m) (hb : b ∈ L A n) : a+b ∈ L A (m+n) := by
  obtain ⟨s, hs, rfl, rfl⟩ := ha
  obtain ⟨t, ht, rfl, rfl⟩ := hb
  refine ⟨s ++ t, ?_, List.sum_append, List.length_append⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (hs z) (ht z)

theorem L_nil (A : AddSubmonoid ℕ) : 0 ∈ L A 0 :=
  ⟨[], by simp, rfl, rfl⟩

theorem Atom.one (ha : Atom A n) : 1 ∈ L A n :=
  ⟨[n], by simpa, by simp, rfl⟩

theorem L_info (hl : l ∈ L A n) : n ∈ A ∧ l ≤ n := by
  obtain ⟨s, hs, rfl, rfl⟩ := hl
  induction s with
  | nil => exact ⟨A.zero_mem, Nat.le_refl 0⟩
  | cons c s ih =>
    obtain ⟨hm, hle⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem c hz))
    have hc := hs c (by simp)
    simp only [List.sum_cons, List.length_cons]
    exact ⟨A.add_mem hc.2.1 hm, by have := hc.1; omega⟩

theorem L_finite (A : AddSubmonoid ℕ) (n : ℕ) : (L A n).Finite :=
  (Set.finite_le_nat n).subset fun _ h => (L_info h).2

theorem L_nonempty_iff : (L A n).Nonempty ↔ n ∈ A := by
  refine ⟨fun ⟨_, h⟩ => (L_info h).1, ?_⟩
  intro hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, L_nil A⟩
    by_cases hat : Atom A n
    · exact ⟨1, hat.one⟩
    have ht : ¬ (∀ u ∈ A, ∀ v ∈ A, n = u + v → u = 0 ∨ v = 0) :=
      fun h => hat ⟨Nat.pos_of_ne_zero hz, hn, h⟩
    simp only [not_forall, not_or] at ht
    obtain ⟨u, hu, v, hv, he, hn₁, hn₂⟩ := ht
    obtain ⟨a, ha⟩ := ih u (by omega) hu
    obtain ⟨b, hb⟩ := ih v (by omega) hv
    exact ⟨a+b, he.symm ▸ L_add ha hb⟩

theorem mul_mem (k : ℕ) (hm : m ∈ A) : k * m ∈ A := by
  induction k with
  | zero => simp
  | succ k ih => simpa [Nat.succ_mul] using A.add_mem ih hm

theorem glue_swap (A B : AddSubmonoid ℕ) (x y : ℕ) :
    glue A B x y = glue B A y x := by
  ext n
  constructor <;> rintro ⟨u, hu, v, hv, rfl⟩ <;> exact ⟨v, hv, u, hu, Nat.add_comm _ _⟩

theorem Valid.swap (h : Valid A B x y) : Valid B A y x :=
  ⟨h.yp, h.xp, h.ym, h.xm, h.yn, h.xn, h.cop.symm⟩

theorem scaled_mem (hu : u ∈ A) : y*u ∈ glue A B x y :=
  ⟨u, hu, 0, B.zero_mem, by simp⟩

theorem Valid.split (h : Valid A B x y) (he : y*n = y*u + x*v) :
    ∃ k, n = u + k*x ∧ v = k*y := by
  have hd : y ∣ x*v := (Nat.dvd_add_right (Nat.dvd_mul_right y u)).mp
    (he ▸ Nat.dvd_mul_right y n : y ∣ y*u + x*v)
  obtain ⟨k, hk⟩ := h.cop.symm.dvd_of_dvd_mul_left hd
  refine ⟨k, Nat.mul_left_cancel h.yp ?_, hk.trans (Nat.mul_comm y k)⟩
  rw [Nat.mul_add, he, hk, Nat.mul_left_comm x y, Nat.mul_comm x k]

theorem Valid.scale_atom (h : Valid A B x y) (ha : Atom A n) :
    Atom (glue A B x y) (y*n) := by
  refine ⟨Nat.mul_pos h.yp ha.1, scaled_mem ha.2.1, ?_⟩
  rintro _ ⟨a, ha₁, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩ he
  rw [Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add] at he
  obtain ⟨k, hk, hk'⟩ := h.split he
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hk hk'
    rcases ha.2.2 a ha₁ c hc hk with h0 | h0
    · left
      simp [h0, show b = 0 by omega]
    · right
      simp [h0, show d = 0 by omega]
  | succ k =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hk
    rcases ha.2.2 _ (A.add_mem (A.add_mem ha₁ hc) (mul_mem k h.xm)) x h.xm hk with h0 | h0
    · rw [h0, Nat.zero_add] at hk
      exact (h.xn (hk ▸ ha)).elim
    · exact (Nat.ne_of_gt h.xp h0).elim

theorem atom_of_scaled (hy : 0 < y) (hm : n ∈ A) (ha : Atom (glue A B x y) (y*n)) :
    Atom A n := by
  refine ⟨Nat.pos_of_ne_zero (by intro e; have := ha.1; simp [e] at this), hm, ?_⟩
  intro u hu v hv he
  have hzero := ha.2.2 _ (scaled_mem hu) _ (scaled_mem hv) (by rw [he, Nat.mul_add])
  simpa [Nat.ne_of_gt hy] using hzero

theorem Valid.atoms (h : Valid A B x y) :
    Atom (glue A B x y) n ↔
    (∃ u, Atom A u ∧ n = y*u) ∨ (∃ v, Atom B v ∧ n = x*v) := by
  constructor
  · intro ha
    obtain ⟨u, hu, v, hv, he⟩ := ha.2.1
    have hv' : x*v ∈ glue A B x y := by rw [glue_swap]; exact scaled_mem hv
    rcases ha.2.2 _ (scaled_mem hu) _ hv' he with hz | hz
    · rw [hz, Nat.zero_add] at he
      rw [glue_swap, he] at ha
      exact Or.inr ⟨v, atom_of_scaled h.xp hv ha, he⟩
    · rw [hz, Nat.add_zero] at he
      rw [he] at ha
      exact Or.inl ⟨u, atom_of_scaled h.yp hu ha, he⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact h.scale_atom hu
    · rw [glue_swap]
      exact h.swap.scale_atom hv

theorem Valid.scale_L (h : Valid A B x y) (hl : l ∈ L A n) :
    l ∈ L (glue A B x y) (y*n) := by
  obtain ⟨s, hs, rfl, rfl⟩ := hl
  induction s with
  | nil => simpa using L_nil (glue A B x y)
  | cons z s ih =>
    have ht := ih (fun i hi => hs i (List.mem_cons_of_mem z hi))
    have hz := (h.scale_atom (hs z (by simp))).one
    rw [List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_comm s.length]
    exact L_add hz ht

theorem Valid.join (h : Valid A B x y) (ha : a ∈ L A u) (hb : b ∈ L B v) :
    a+b ∈ L (glue A B x y) (y*u+x*v) := by
  apply L_add (h.scale_L ha)
  rw [glue_swap]
  exact h.swap.scale_L hb

theorem Valid.fibre (h : Valid A B x y) :
    l ∈ L (glue A B x y) n ↔ ∃ u v, n = y*u + x*v ∧ l ∈ plus (L A u) (L B v) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    induction s with
    | nil => exact ⟨0, 0, by simp, 0, L_nil A, 0, L_nil B, rfl⟩
    | cons z s ih =>
      obtain ⟨u, v, hn, a, ha, b, hb, hl⟩ := ih (fun i hi => hs i (List.mem_cons_of_mem z hi))
      rw [List.sum_cons, List.length_cons, hn, hl]
      rcases h.atoms.mp (hs z (by simp)) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨t+u, v, by rw [Nat.mul_add, Nat.add_assoc], 1+a, L_add ht.one ha, b, hb, by omega⟩
      · exact ⟨u, t+v, by rw [Nat.mul_add]; omega, a, ha, 1+b, L_add ht.one hb, by omega⟩
  · rintro ⟨u, v, rfl, a, ha, b, hb, rfl⟩
    exact h.join ha hb

theorem Valid.multiple (h : Valid A B x y) :
    l ∈ L (glue A B x y) (y*n) ↔
      ∃ k ≤ n/x, l ∈ plus (L A (n-k*x)) (L B (k*y)) := by
  rw [h.fibre]
  constructor
  · rintro ⟨u, v, he, hl⟩
    obtain ⟨k, hk, rfl⟩ := h.split he
    refine ⟨k, (Nat.le_div_iff_mul_le h.xp).mpr (by omega), ?_⟩
    rwa [show n-k*x = u by omega]
  · rintro ⟨k, hk, hl⟩
    refine ⟨n-k*x, k*y, ?_, hl⟩
    have hle := (Nat.le_div_iff_mul_le h.xp).mp hk
    rw [Nat.mul_left_comm x k, Nat.mul_comm x y, Nat.mul_left_comm k y, ← Nat.mul_add,
      Nat.sub_add_cancel hle]

theorem Valid.multiple_right (h : Valid A B x y) :
    l ∈ L (glue A B x y) (x*n) ↔
      ∃ k ≤ n/y, l ∈ plus (L B (n-k*y)) (L A (k*x)) := by
  rw [glue_swap]
  exact h.swap.multiple

theorem plus_zero (A : AddSubmonoid ℕ) (S : Set ℕ) : plus S (L A 0) = S := by
  ext l
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have := (L_info hb).2
    rwa [show b = 0 by omega, Nat.add_zero]
  · exact fun hl => ⟨l, hl, 0, L_nil A, rfl⟩

theorem Valid.left (h : Valid A B x y) (hn : n < x) :
    L (glue A B x y) (y*n) = L A n := by
  ext l
  rw [h.multiple, Nat.div_eq_of_lt hn]
  simp [plus_zero]

theorem Valid.right (h : Valid A B x y) (hn : n < y) :
    L (glue A B x y) (x*n) = L B n := by
  rw [glue_swap]
  exact h.swap.left hn

theorem Valid.cross (h : Valid A B x y) :
    L (glue A B x y) (x*y) = L A x ∪ L B y := by
  ext l
  constructor
  · intro hl
    rw [Nat.mul_comm x y, h.multiple, Nat.div_self h.xp] at hl
    obtain ⟨k, hk, hl⟩ := hl
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · exact Or.inl (by simpa [plus_zero] using hl)
    · simp only [Nat.one_mul, Nat.sub_self] at hl
      obtain ⟨a, ha, b, hb, rfl⟩ := hl
      have := (L_info ha).2
      right
      rwa [show a = 0 by omega, Nat.zero_add]
  · rintro (hl | hl)
    · rw [Nat.mul_comm x y]
      exact h.scale_L hl
    · rw [glue_swap]
      exact h.swap.scale_L hl

#print axioms Gluing.L_nonempty_iff
#print axioms Gluing.Valid.atoms
#print axioms Gluing.Valid.fibre
#print axioms Gluing.Valid.multiple
#print axioms Gluing.Valid.multiple_right
#print axioms Gluing.Valid.cross
#print axioms Gluing.Valid.left
#print axioms Gluing.Valid.right
end Gluing
