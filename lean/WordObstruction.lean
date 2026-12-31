import Init

namespace WordObstruction

universe u

/-- Remove one occurrence, retaining all elements distinct from it. -/
theorem removeMember {X : Type u} {x : X} {ys : List X} (hx : x ∈ ys) :
    ∃ rest : List X, ys.length = rest.length + 1 ∧
      ∀ y, y ∈ ys → y ≠ x → y ∈ rest := by
  induction ys with
  | nil => cases hx
  | cons a ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst a
      refine ⟨ys, rfl, ?_⟩
      intro y hy hne
      exact (List.mem_cons.mp hy).resolve_left hne
    · obtain ⟨rest, hlen, keep⟩ := ih h
      refine ⟨a :: rest, congrArg Nat.succ hlen, ?_⟩
      intro y hy hne
      rcases List.mem_cons.mp hy with ha | ht
      · exact List.mem_cons.mpr (.inl ha)
      · exact List.mem_cons.mpr (.inr (keep y ht hne))

/-- A duplicate-free list included by membership cannot be longer. -/
theorem lengthLeOfIncluded {X : Type u} {xs ys : List X} (nd : xs.Nodup)
    (inc : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨rest, hlen, keep⟩ := removeMember (inc x (List.mem_cons.mpr (.inl rfl)))
    have hsub : ∀ y, y ∈ xs → y ∈ rest := by
      intro y hy
      apply keep y (inc y (List.mem_cons.mpr (.inr hy)))
      intro heq
      exact fresh (heq ▸ hy)
    rw [List.length_cons, hlen]
    exact Nat.succ_le_succ (ih (ys := rest) tail hsub)

theorem lengthLtOfExtra {X : Type u} {xs ys : List X} {x : X} (nd : xs.Nodup)
    (inc : ∀ y, y ∈ xs → y ∈ ys) (hx : x ∈ ys) (fresh : x ∉ xs) :
    xs.length < ys.length := by
  have hnd : (x :: xs).Nodup := List.nodup_cons.mpr ⟨fresh, nd⟩
  change (x :: xs).length ≤ ys.length
  apply lengthLeOfIncluded hnd
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · exact h.symm ▸ hx
  · exact inc y h

variable {Z : Type u} [Zero Z]

theorem zeroPairsNodup {zs : List Z} (nd : zs.Nodup) :
    (zs.map (fun z => ((0 : Z), z))).Nodup := by
  induction zs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail⟩
    intro h
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp h
    have hyz : y = z := congrArg Prod.snd heq
    exact fresh (hyz ▸ hy)

/-- The two-copy solutions with first coordinate zero are a copy of the
one-copy solutions. Equality of counts rules out every other solution. -/
theorem lengthEqIff (A T : Z → Z) (hA : A 0 = 0) (hT : T 0 = 0)
    (zs : List Z) (ps : List (Z × Z)) (nz : zs.Nodup) (np : ps.Nodup)
    (one : ∀ z, z ∈ zs ↔ A z = 0)
    (two : ∀ z z', (z, z') ∈ ps ↔ A z = 0 ∧ A z' = T z) :
    zs.length = ps.length ↔
      ∀ z, A z = 0 → (∃ z', A z' = T z) → z = 0 := by
  let base := zs.map (fun z => ((0 : Z), z))
  have nd : base.Nodup := zeroPairsNodup nz
  have size : base.length = zs.length := List.length_map (fun z => ((0 : Z), z))
  have inc : ∀ p, p ∈ base → p ∈ ps := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact (two 0 z).mpr ⟨hA, ((one z).mp hz).trans hT.symm⟩
  constructor
  · intro heq z hz hex
    obtain ⟨z', hz'⟩ := hex
    apply Classical.byContradiction
    intro hne
    have extra : (z, z') ∈ ps := (two z z').mpr ⟨hz, hz'⟩
    have fresh : (z, z') ∉ base := by
      intro hp
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hp
      exact hne (congrArg Prod.fst hy.symm)
    exact (Nat.ne_of_lt (lengthLtOfExtra nd inc extra fresh)) (size.trans heq)
  · intro vanish
    have rev : ∀ p, p ∈ ps → p ∈ base := by
      rintro ⟨z, z'⟩ hp
      obtain ⟨hz, hz'⟩ := (two z z').mp hp
      have hzero := vanish z hz ⟨z', hz'⟩
      subst z
      exact List.mem_map.mpr ⟨z', (one z').mpr (hz'.trans hT), rfl⟩
    exact size.symm.trans (Nat.le_antisymm (lengthLeOfIncluded nd inc)
      (lengthLeOfIncluded np rev))

theorem twoPowInjective {m n : Nat} (h : (2 : Nat) ^ m = 2 ^ n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.pow_zero, Nat.pow_succ] at h
      omega
  | succ m ih =>
    cases n with
    | zero =>
      rw [Nat.pow_succ, Nat.pow_zero] at h
      omega
    | succ n =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      exact congrArg Nat.succ (ih (n := n) (by omega))

/-- For a free circle scalar, equality of both the exponent and the
bottom-pair count is equivalent to the vanishing test with zero initial exponent. -/
theorem freeIdempotenceIff (A T : Z → Z) (hA : A 0 = 0) (hT : T 0 = 0)
    (zs : List Z) (ps : List (Z × Z)) (nz : zs.Nodup) (np : ps.Nodup)
    (one : ∀ z, z ∈ zs ↔ A z = 0)
    (two : ∀ z z', (z, z') ∈ ps ↔ A z = 0 ∧ A z' = T z)
    (a c1 c2 b1 b2 : Nat) (hc : 2 * c1 ≤ c2) (hb : b1 ≤ b2)
    (count1 : zs.length = 2 ^ (c1 + b1)) (count2 : ps.length = 2 ^ (c2 + b2)) :
    (a + c1 = 2 * a + c2 ∧ b2 = b1) ↔
      a = 0 ∧ (∀ z, A z = 0 → (∃ z', A z' = T z) → z = 0) := by
  rw [← lengthEqIff A T hA hT zs ps nz np one two, count1, count2]
  constructor
  · rintro ⟨hscalar, hpairs⟩
    have hd : c1 + b1 = c2 + b2 := by omega
    exact ⟨by omega, congrArg (fun d : Nat => (2 : Nat) ^ d) hd⟩
  · rintro ⟨ha, heq⟩
    have hd := twoPowInjective heq
    constructor <;> omega

end WordObstruction
