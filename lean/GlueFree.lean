import GlueExtremes

/-! Zero gap bound and the case of two free factors. Every admissible gluing
has two distinct scaled atoms. This part does not require cofiniteness. -/

namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y a b D E n : ℕ}

theorem zero_bounds_iff (A : AddSubmonoid ℕ) :
    Bounds A 0 ↔ ∀ n, ¬ Two (L A n) := by
  constructor
  · rintro h n ⟨i, hi, j, hj, hij⟩
    have hc : ∀ z ∈ L A n, i < z → i+1 ≤ z := fun _ _ hz => hz
    have := ((h n).cut_iff (fun _ hz => hz) hc (by omega) hi hj).mp le_rfl
    omega
  · rintro h n d ⟨i, hi, hi', hd, _⟩
    exact (h n ⟨i, hi, _, hi', by omega⟩).elim

theorem Sharp.zero_iff_no_two (h : Sharp A D) :
    D = 0 ↔ ∀ n, ¬ Two (L A n) := by
  constructor
  · intro hD
    exact (zero_bounds_iff A).mp (hD ▸ h.1)
  · intro hn
    rcases h.2 with hz | ⟨m, i, hi, hi', hd, _⟩
    · exact hz
    · exact (hn m ⟨i, hi, _, hi', by omega⟩).elim

private theorem distinct_atoms (ha : Atom A a) (hb : Atom A b) (hne : a ≠ b) :
    Two (L A (a*b)) := by
  have hl := ha.repeat_length b
  have hr := hb.repeat_length a
  rw [Nat.mul_comm b a] at hr
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact ⟨a, hr, b, hl, hab⟩
  · exact ⟨b, hl, a, hr, hab⟩

theorem Sharp.zero_iff_extremes (h : Sharp A D) (e : Extremes A a b) :
    D = 0 ↔ a = b := by
  rw [h.zero_iff_no_two]
  constructor
  · intro ht
    by_contra hne
    exact ht _ (distinct_atoms e.1 e.2.1 hne)
  · intro he
    subst b
    rintro n ⟨i, hi, j, hj, hij⟩
    have hji := (e.at_length hj).1.trans (e.at_length hi).2
    exact (Nat.not_le.mpr hij) (Nat.le_of_mul_le_mul_left hji e.1.1)

private theorem top_extremes : Extremes (⊤ : AddSubmonoid ℕ) 1 1 := by
  have h1 : Atom (⊤ : AddSubmonoid ℕ) 1 :=
    ⟨by omega, trivial, fun _ _ _ _ he => by omega⟩
  refine ⟨h1, h1, ?_⟩
  intro p hp
  have hp' := hp.1
  have hz := hp.2.2 1 (by trivial) (p-1) (by trivial) (by omega)
  omega

theorem free_lengths (n : ℕ) : L ⊤ n = {n} := by
  ext i
  constructor
  · intro hi
    obtain ⟨h₁, h₂⟩ := top_extremes.at_length hi
    simp only [Nat.one_mul] at h₁ h₂
    exact Nat.le_antisymm h₁ h₂
  · intro hi
    change i = n at hi
    subst i
    simpa using top_extremes.1.repeat_length n

private theorem free_bounds (D : ℕ) : Bounds ⊤ D := by
  intro n d hd
  rw [free_lengths] at hd
  obtain ⟨i, hi, hi', hpos, _⟩ := hd
  change i = n at hi
  change i+d = n at hi'
  omega

theorem Sharp.zero_iff_top (h : Sharp A D) (hc : Cof A) : D = 0 ↔ A = ⊤ := by
  constructor
  · intro hD
    obtain ⟨a, b, he⟩ := hc.extr
    exact he.top hc ((h.zero_iff_extremes he).mp hD)
  · intro hA
    subst A
    exact (h.zero_iff_extremes top_extremes).mpr rfl

/-- Both coordinates of an admissible pair are composite in their factors.
In particular no two atoms from different sides can coincide after scaling. -/
theorem Valid.atoms_disjoint (h : Valid A B x y) (ha : Atom A a) (b : ℕ) :
    y*a ≠ x*b := by
  intro he
  have hd : x ∣ y*a := by rw [he]; exact Nat.dvd_mul_right _ _
  obtain ⟨k, hk⟩ := h.cop.dvd_of_dvd_mul_left hd
  cases k with
  | zero =>
    have := ha.1
    simp at hk
    omega
  | succ k =>
    rw [Nat.mul_succ, Nat.mul_comm x k] at hk
    rcases ha.2.2 _ (mul_mem k h.xm) x h.xm hk with hz | hz
    · rw [hz, Nat.zero_add] at hk
      exact h.xn (hk ▸ ha)
    · exact Nat.ne_of_gt h.xp hz

theorem Valid.nontrivial (h : Valid A B x y) :
    ∃ n, Two (L (glue A B x y) n) := by
  obtain ⟨_, hi⟩ := L_nonempty_iff.mpr h.xm
  obtain ⟨_, hj⟩ := L_nonempty_iff.mpr h.ym
  obtain ⟨u, hu, _⟩ := L_first hi h.xp
  obtain ⟨v, hv, _⟩ := L_first hj h.yp
  have hv' : Atom (glue A B x y) (x*v) := h.atoms.mpr (Or.inr ⟨v, hv, rfl⟩)
  exact ⟨_, distinct_atoms (h.scale_atom hu) hv' (h.atoms_disjoint hu v)⟩

theorem Valid.sharp_pos (h : Valid A B x y) (he : Sharp (glue A B x y) E) :
    0 < E := by
  obtain ⟨n, hn⟩ := h.nontrivial
  exact Nat.pos_of_ne_zero (fun hz => he.zero_iff_no_two.mp hz n hn)

theorem Valid.free_sharp (h : Valid ⊤ ⊤ x y) :
    Sharp (glue ⊤ ⊤ x y) (x-y+(y-x)) ∧
    Witness (glue ⊤ ⊤ x y) (x-y+(y-x)) := by
  let D := x-y+(y-x)
  have hne : y ≠ x := by simpa using h.atoms_disjoint top_extremes.1 1
  have pairs : ∀ i ∈ L ⊤ x ∪ L ⊤ y, ∀ j ∈ L ⊤ x ∪ L ⊤ y, i < j → i+D = j := by
    simp only [free_lengths, Set.mem_union, Set.mem_singleton_iff]
    intro i hi j hj hij
    dsimp [D]
    omega
  have ht : Two (L ⊤ x ∪ L ⊤ y) := by
    rw [free_lengths, free_lengths]
    rcases lt_or_gt_of_ne hne with hxy | hxy
    · exact ⟨y, Or.inr rfl, x, Or.inl rfl, hxy⟩
    · exact ⟨x, Or.inl rfl, y, Or.inr rfl, hxy⟩
  have hs : Sep (L ⊤ x ∪ L ⊤ y) D := fun i hi j hj hij => (pairs i hi j hj hij).le
  have hb : BoundedGaps (L ⊤ x ∪ L ⊤ y) D := by
    rintro d ⟨i, hi, hi', hd, _⟩
    have := pairs i hi _ hi' (by omega)
    omega
  have hg : Gap (L ⊤ x ∪ L ⊤ y) D := by
    obtain ⟨i, hi, j, hj, hij⟩ := ht
    have he := pairs i hi j hj hij
    exact ⟨i, hi, by rwa [he], by omega, fun z hz hiz => hs i hi z hz hiz⟩
  rw [← h.cross] at ht hs hg
  exact ⟨⟨h.bound (free_bounds D) (free_bounds D) hb, Or.inr ⟨x*y, hg⟩⟩, x*y, ht, hs⟩

theorem Valid.free_byGaps (h : Valid ⊤ ⊤ x y) : ByGaps (glue ⊤ ⊤ x y) :=
  ⟨_, h.free_sharp.1.1, h.free_sharp.2⟩

#print axioms Gluing.Sharp.zero_iff_no_two
#print axioms Gluing.Sharp.zero_iff_extremes
#print axioms Gluing.Sharp.zero_iff_top
#print axioms Gluing.Valid.atoms_disjoint
#print axioms Gluing.Valid.nontrivial
#print axioms Gluing.Valid.sharp_pos
#print axioms Gluing.Valid.free_sharp
#print axioms Gluing.Valid.free_byGaps

end Gluing
