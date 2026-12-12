import CoverBasic

/-! Separate rows, columns and the unused mixed classes of a covering. -/
namespace CoverIndex
open Finset
noncomputable section

variable {m n d e x y : ℕ} {f : ℕ → ℕ}

lemma mem_hits : x ∈ hits m f ↔ ∃ i ∈ mods m, x ∈ cell m i (f i) :=
  mem_biUnion

/-- Pick a responsible divisor for a covered point. The value 1 designates a miss. -/
def pick (m : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ hits m f then (mem_hits.mp h).choose else 1

lemma pick_of_hit (h : x ∈ hits m f) :
    pick m f x ∈ mods m ∧ x ∈ cell m (pick m f x) (f (pick m f x)) := by
  rw [pick, dite_eq_left h]
  exact (mem_hits.mp h).choose_spec

lemma pick_of_miss (h : x ∉ hits m f) : pick m f x = 1 := by
  rw [pick, dite_eq_right h]

/-- Restrict attention to moduli whose second factor equals e. -/
def slice (f : ℕ → ℕ) (e d : ℕ) : ℕ := f (d * e)

def row (m : ℕ) (f : ℕ → ℕ) (x e : ℕ) : ℕ :=
  f (pick m (slice f e) x * e)

def rows (m n : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range m).biUnion fun x => {x} ×ˢ hits n (row m f x)

def columns (m n : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range n).biUnion fun y => hits m (slice f (pick n f y)) ×ˢ {y}

def discarded (m : ℕ) (f : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  (cell m d (f d)).filter fun x => pick m f x ≠ d

def extrasAt (m n : ℕ) (f : ℕ → ℕ) (e : ℕ) : Finset (ℕ × ℕ) :=
  (mods m).biUnion fun d => discarded m (slice f e) d ×ˢ cell n e (f (d * e))

def extras (m n : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (mods n).biUnion (extrasAt m n f)

lemma mem_rows (hx : x < m) (hy : y ∈ hits n (row m f x)) :
    (x, y) ∈ rows m n f :=
  mem_biUnion.mpr ⟨x, mem_range.mpr hx, mem_product.mpr ⟨mem_singleton_self x, hy⟩⟩

lemma mem_columns (hy : y < n) (hx : x ∈ hits m (slice f (pick n f y))) :
    (x, y) ∈ columns m n f :=
  mem_biUnion.mpr ⟨y, mem_range.mpr hy, mem_product.mpr ⟨hx, mem_singleton_self y⟩⟩

/-- The column through a pure second-coordinate hit can use its own responsible
modulus. If the column misses x, the row at x uses the original pure class. -/
lemma route_second (hx : x < m) (hy : y < n) (hb : y ∈ hits n f) :
    (x, y) ∈ rows m n f ∪ columns m n f := by
  by_cases h : x ∈ hits m (slice f (pick n f y))
  · exact mem_union_right _ (mem_columns hy h)
  apply mem_union_left
  apply mem_rows hx
  refine mem_hits.mpr ⟨pick n f y, (pick_of_hit hb).1, ?_⟩
  rw [row, pick_of_miss h, one_mul]
  exact (pick_of_hit hb).2

lemma route_first (hx : x < m) (hy : y < n) (ha : x ∈ hits m f) :
    (x, y) ∈ rows m n f ∪ columns m n f := by
  by_cases hb : y ∈ hits n f
  · exact route_second hx hy hb
  apply mem_union_right
  apply mem_columns hy
  have he : slice f 1 = f := by funext d; rw [slice, mul_one]
  rwa [pick_of_miss hb, he]

lemma route_mixed (hd : d ∈ mods m) (he : e ∈ mods n)
    (hu : x ∈ cell m d (f (d * e))) (hv : y ∈ cell n e (f (d * e))) :
    (x, y) ∈ rows m n f ∪ columns m n f ∪ extras m n f := by
  by_cases h : pick m (slice f e) x = d
  · apply mem_union_left
    apply mem_union_left
    apply mem_rows (mem_cell.mp hu).1
    refine mem_hits.mpr ⟨e, he, ?_⟩
    rwa [row, h]
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨e, he, mem_biUnion.mpr ⟨d, hd, mem_product.mpr ⟨?_, hv⟩⟩⟩
    exact mem_filter.mpr ⟨hu, h⟩

lemma route {z : ℕ} (hm : 0 < m) (hn : 0 < n) (hz : z ∈ hits (m * n) f) :
    (z % m, z % n) ∈ rows m n f ∪ columns m n f ∪ extras m n f := by
  obtain ⟨i, hi, hzi⟩ := mem_hits.mp hz
  obtain ⟨hi1, hi', _⟩ := mem_mods.mp hi
  obtain ⟨d, e, hd, he, rfl⟩ := dvd_mul.mp hi'
  have hx := Nat.mod_lt z hm
  have hy := Nat.mod_lt z hn
  have hcong := (mem_cell.mp hzi).2
  have hu : z % m ∈ cell m d (f (d * e)) :=
    mem_cell.mpr ⟨hx, ((Nat.mod_modEq z m).of_dvd hd).trans (hcong.of_mul_right _)⟩
  have hv : z % n ∈ cell n e (f (d * e)) :=
    mem_cell.mpr ⟨hy, ((Nat.mod_modEq z n).of_dvd he).trans (hcong.of_mul_left _)⟩
  by_cases hd1 : d = 1
  · subst d
    rw [one_mul] at hi1 hv
    exact mem_union_left _ (route_second hx hy
      (mem_hits.mpr ⟨e, mem_mods.mpr ⟨hi1, he, hn.ne'⟩, hv⟩))
  have hdm := mem_mods.mpr ⟨hd1, hd, hm.ne'⟩
  by_cases he1 : e = 1
  · subst e
    rw [mul_one] at hu
    exact mem_union_left _ (route_first hx hy (mem_hits.mpr ⟨d, hdm, hu⟩))
  exact route_mixed hdm (mem_mods.mpr ⟨he1, he, hn.ne'⟩) hu hv

lemma card_rows (m n : ℕ) (f : ℕ → ℕ) : #(rows m n f) ≤ m * r n := by
  have h := card_biUnion_le_card_mul (range m)
    (fun x => ({x} : Finset ℕ) ×ˢ hits n (row m f x)) (r n) (by
      intro x _
      rw [card_product, card_singleton, one_mul]
      exact card_hits_le _ _)
  rwa [card_range] at h

lemma card_columns (m n : ℕ) (f : ℕ → ℕ) : #(columns m n f) ≤ n * r m := by
  have h := card_biUnion_le_card_mul (range n)
    (fun y => hits m (slice f (pick n f y)) ×ˢ ({y} : Finset ℕ)) (r m) (by
      intro y _
      rw [card_product, card_singleton, mul_one]
      exact card_hits_le _ _)
  rwa [card_range] at h

lemma card_routed (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) (f : ℕ → ℕ) :
    #(hits (m * n) f) ≤ m * r n + n * r m + #(extras m n f) := by
  have h : #(hits (m * n) f) ≤ #(rows m n f ∪ columns m n f ∪ extras m n f) := by
    apply card_le_card_of_injOn (fun z => (z % m, z % n))
    · exact fun _ hz => route hm hn hz
    intro z hz w hw heq
    have hz' := mem_range.mp (points_subset _ _ _ hz)
    have hw' := mem_range.mp (points_subset _ _ _ hw)
    have he : z ≡ w [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hz', Nat.mod_eq_of_lt hw'] using he
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (card_rows m n f) (card_columns m n f))) _))

end
end CoverIndex
