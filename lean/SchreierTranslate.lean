import SchreierBasic

namespace SchreierCount
open Finset

private def shift (a : ℕ) : ℕ ↪ ℕ :=
  ⟨fun x => x + a, fun _ _ h => Nat.add_right_cancel h⟩

private lemma above_offset {p q r a m : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : s ∈ family p q (q * a + r) m) {x : ℕ} (hx : x ∈ s) : a < x := by
  have hpos := Nat.mul_pos hp (card_pos.mpr ⟨x, hx⟩)
  have hbound := ((mem_family.mp hs).2 x hx).2.2
  by_contra! h
  have := Nat.mul_le_mul_left q h
  omega

private lemma mem_shift {p q r a n : ℕ} {s : Finset ℕ} (hp : 0 < p) :
    s.map (shift a) ∈ family p q (q * a + r) (n + a) ↔ s ∈ family p q r n := by
  constructor
  · intro hs
    obtain ⟨hn, hall⟩ := mem_family.mp hs
    obtain ⟨y, hy, he⟩ := mem_map.mp hn
    have hyn : y = n := Nat.add_right_cancel he
    refine mem_family.mpr ⟨hyn ▸ hy, fun x hx => ?_⟩
    have hx' : x + a ∈ s.map (shift a) := mem_map.mpr ⟨x, hx, rfl⟩
    have hpos := above_offset hp hs hx'
    obtain ⟨_, hle, hbound⟩ := hall _ hx'
    rw [card_map, Nat.mul_add] at hbound
    omega
  · intro hs
    obtain ⟨hn, hall⟩ := mem_family.mp hs
    refine mem_family.mpr ⟨mem_map.mpr ⟨n, hn, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x, hx, he⟩ := mem_map.mp hy
    change x + a = y at he
    subst y
    obtain ⟨hpos, hle, hbound⟩ := hall x hx
    rw [card_map, Nat.mul_add]
    omega

theorem translate {p q r a n : ℕ} (hp : 0 < p) :
    count p q (q * a + r) (n + a) = count p q r n := by
  unfold count
  congr 1
  symm
  refine card_bij (fun s _ => s.map (shift a)) (fun _ hs => (mem_shift hp).mpr hs)
    (fun _ _ _ _ h => map_injective _ h) ?_
  intro t ht
  have he : (t.image (fun y => y - a)).map (shift a) = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      change z - a + a ∈ t
      rwa [Nat.sub_add_cancel (above_offset hp ht hz).le]
    · intro hy
      exact mem_map.mpr ⟨y - a, mem_image.mpr ⟨y, hy, rfl⟩,
        Nat.sub_add_cancel (above_offset hp ht hy).le⟩
  exact ⟨_, (mem_shift hp).mp (he.symm ▸ ht), he⟩

theorem scale {p q g : ℕ} (hg : 0 < g) :
    ordinary (g * p) (g * q) = ordinary p q ∧ maximal (g * p) (g * q) = maximal p q := by
  have hf (n : ℕ) : family (g * p) (g * q) 0 n = family p q 0 n := by
    ext s
    simp only [mem_family, Nat.add_zero, Nat.mul_assoc, Nat.mul_le_mul_left_iff hg]
  have he (n : ℕ) : exactFamily (g * p) (g * q) n = exactFamily p q n := by
    ext s
    simp only [mem_exact, hf, Nat.mul_assoc, Nat.mul_right_inj hg.ne']
  constructor
  · funext n
    unfold ordinary count
    rw [hf]
  · funext n
    unfold maximal
    rw [he]

end SchreierCount
