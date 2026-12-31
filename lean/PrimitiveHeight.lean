import Init

namespace PrimitiveHeight

/- Each row m has columns 0,...,p m - 1. The list ms records the available
   row labels. No bound on the number of columns is needed. -/

def coef : Nat → Nat
  | 0 => 1
  | j + 1 => 3 * coef j + 2^j

theorem coef_formula (j : Nat) : coef j + 2^j = 2 * 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [coef, Nat.pow_succ, Nat.pow_succ]
    omega

private theorem coef_bound (j : Nat) : 2^j ≤ coef j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [coef, Nat.pow_succ]
    omega

def weight (m j : Nat) := m * coef j

private theorem weight_step (m j : Nat) : weight m (j+1) ≤ 4 * weight m j := by
  have hc : coef (j+1) ≤ 4 * coef j := by
    have := coef_bound j
    rw [coef]
    omega
  unfold weight
  calc
    _ ≤ m * (4 * coef j) := Nat.mul_le_mul_left m hc
    _ = _ := by rw [Nat.mul_left_comm]

def tally : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | m :: ms, f => f m + tally ms f

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => accum f j + f j

def rowCost (m r : Nat) := accum (weight m) r
def cost (ms : List Nat) (p : Nat → Nat) := tally ms (fun m => rowCost m (p m))

def Cut (ms : List Nat) (a : Nat → Nat) (b : Nat) : Prop :=
  ∀ m ∈ ms, ∀ j, (j < a m → weight m j ≤ b) ∧ (a m ≤ j → b ≤ weight m j)

def Window (ms : List Nat) (a p : Nat → Nat) (b radius : Nat) : Prop :=
  ∀ m ∈ ms, ∀ j, (j < a m ∧ p m ≤ j) ∨ (j < p m ∧ a m ≤ j) →
    b ≤ weight m j + radius ∧ weight m j ≤ b + radius

def Stable (ms : List Nat) (p : Nat → Nat) : Prop :=
  ∀ m ∈ ms, ∀ n ∈ ms, ∀ j k, j < p m → p n ≤ k → 4 * weight m j < 5 * weight n k

private theorem tally_term {m : Nat} {ms : List Nat} (hm : m ∈ ms) (f : Nat → Nat) :
    f m ≤ tally ms f := by
  induction ms with
  | nil => simp at hm
  | cons n ms ih =>
    rw [tally]
    rcases List.mem_cons.mp hm with h | h
    · subst n
      omega
    · have := ih h
      omega

private theorem accum_mono (f : Nat → Nat) {r s : Nat} (h : r ≤ s) :
    accum f r ≤ accum f s := by
  induction s with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact Nat.le_refl _
  | succ s ih =>
    by_cases he : r = s + 1
    · subst r
      exact Nat.le_refl _
    · have := ih (by omega)
      change accum f r ≤ accum f s + f s
      omega

private theorem accum_flat (f : Nat → Nat) {r s : Nat}
    (h : ∀ j, r ≤ j → f j = 0) : accum f s ≤ accum f r := by
  induction s with
  | zero => rw [accum]; omega
  | succ s ih =>
    by_cases hs : s < r
    · exact accum_mono f hs
    · rw [accum, h s (by omega), Nat.add_zero]
      exact ih

private def low (b m : Nat) := accum (fun j => b - weight m j)
private def high (b m : Nat) := accum (fun j => weight m j - b)

private theorem row_balance (b m r : Nat) :
    rowCost m r + low b m r = b * r + high b m r := by
  unfold rowCost low high
  induction r with
  | zero => simp [accum]
  | succ r ih =>
    simp only [accum, Nat.mul_succ]
    omega

private theorem cut_row {b m r : Nat}
    (h : ∀ j, (j < r → weight m j ≤ b) ∧ (r ≤ j → b ≤ weight m j)) (s : Nat) :
    high b m r = 0 ∧ low b m s ≤ low b m r := by
  constructor
  · suffices ∀ t, t ≤ r → high b m t = 0 from this r (Nat.le_refl _)
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have he : high b m (t+1) = high b m t + (weight m t - b) := rfl
      rw [he, ih (by omega)]
      have := (h t).1 ht
      omega
  · apply accum_flat
    intro j hj
    exact Nat.sub_eq_zero_of_le ((h j).2 hj)

private def losses (b : Nat) (a p : Nat → Nat) (m : Nat) :=
  low b m (a m) - low b m (p m)

private def rises (b : Nat) (p : Nat → Nat) (m : Nat) := high b m (p m)

private theorem balance {ms : List Nat} {a : Nat → Nat} {b : Nat}
    (h : Cut ms a b) (p : Nat → Nat) :
    cost ms p + b * tally ms a =
      cost ms a + b * tally ms p + tally ms (losses b a p) + tally ms (rises b p) := by
  induction ms with
  | nil => simp [cost, tally]
  | cons m ms ih =>
    have ht : Cut ms a b := fun n hn => h n (List.mem_cons_of_mem _ hn)
    have hb := ih ht
    have h1 := row_balance b m (a m)
    have h2 := row_balance b m (p m)
    obtain ⟨h3,h4⟩ := cut_row (h m (by simp)) (p m)
    have hr : rowCost m (p m) + b * a m =
        rowCost m (a m) + b * p m + losses b a p m + rises b p m := by
      unfold losses rises
      omega
    unfold cost at hb ⊢
    simp only [tally, Nat.mul_add]
    omega

theorem cheapest {ms : List Nat} {a p : Nat → Nat} {b : Nat}
    (h : Cut ms a b) (hc : tally ms a ≤ tally ms p) : cost ms a ≤ cost ms p := by
  have := balance h p
  have := Nat.mul_le_mul_left b hc
  omega

private theorem bounds {ms : List Nat} {a : Nat → Nat} {b e : Nat}
    (h : Cut ms a b) {p : Nat → Nat} (hc : tally ms p = tally ms a)
    (he : cost ms p = cost ms a + e) :
    ∃ l u : Nat, l + u = e ∧ ∀ m ∈ ms, ∀ j,
      (j < p m → weight m j ≤ b + u) ∧ (p m ≤ j → b ≤ weight m j + l) := by
  refine ⟨tally ms (losses b a p), tally ms (rises b p), ?_, ?_⟩
  · have hb := balance h p
    rw [hc] at hb
    omega
  · intro m hm j
    constructor
    · intro hj
      have hr := tally_term hm (rises b p)
      have ha := accum_mono (fun i => weight m i - b) hj
      change high b m j + (weight m j - b) ≤ rises b p m at ha
      omega
    · intro hj
      by_cases hj' : j < a m
      · have hl := tally_term hm (losses b a p)
        have ha := accum_mono (fun i => b - weight m i) hj'
        have ha' := accum_mono (fun i => b - weight m i) hj
        change low b m j + (b - weight m j) ≤ low b m (a m) at ha
        change low b m (p m) ≤ low b m j at ha'
        change low b m (a m) - low b m (p m) ≤ tally ms (losses b a p) at hl
        omega
      · have := (h m hm j).2 (by omega)
        omega

theorem transfer {ms : List Nat} {a p : Nat → Nat} {b e : Nat}
    (h : Cut ms a b) (hc : tally ms p = tally ms a)
    (he : cost ms p = cost ms a + e) :
    Window ms a p b e ∧ (5 * e < b → Stable ms p) := by
  obtain ⟨l,u,hu,hb⟩ := bounds h hc he
  constructor
  · intro m hm j hj
    rcases hj with ⟨ha,hp⟩ | ⟨hp,ha⟩
    · have hl := (hb m hm j).2 hp
      have hr := (h m hm j).1 ha
      omega
    · have hl := (h m hm j).2 ha
      have hr := (hb m hm j).1 hp
      omega
  · intro hbig m hm n hn j k hj hk
    have hs := (hb m hm j).1 hj
    have ho := (hb n hn k).2 hk
    omega

/- Lists represent unordered sets. Primitivity excludes duplicates, since
   equal entries divide each other. -/

def apart (x y : Nat) := (¬ x ∣ y) ∧ (¬ y ∣ x)

def Primitive : List Nat → Prop
  | [] => True
  | x :: xs => 0 < x ∧ (∀ y ∈ xs, apart x y) ∧ Primitive xs

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

def Attains (n k : Nat) : Prop :=
  2 ≤ k ∧ ∃ xs : List Nat, Primitive xs ∧ xs.length = k ∧ mass xs = n

def Maximum (n k : Nat) : Prop :=
  Attains n k ∧ ∀ j, Attains n j → j ≤ k

private theorem perm_mass {xs ys : List Nat} (h : xs.Perm ys) : mass xs = mass ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [mass, ih]
  | swap => simp only [mass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mass_append (xs ys : List Nat) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append, mass, ih, Nat.add_assoc]

private theorem prim_append {xs ys : List Nat} (hx : Primitive xs) (hy : Primitive ys)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, apart x y) : Primitive (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨hp,ha,ht⟩ := hx
    refine ⟨hp, ?_, ih ht (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩
    intro y hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ha y hmem
    · exact h x (by simp) y hmem

def tab (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | j+1 => f j :: tab f j

private theorem tab_mem {f : Nat → Nat} {x r : Nat} :
    x ∈ tab f r ↔ ∃ j, j < r ∧ x = f j := by
  induction r with
  | zero => simp [tab]
  | succ r ih =>
    rw [tab, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,h⟩)
      · exact ⟨r, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j = r
      · subst j
        exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩

def layout : List Nat → (Nat → Nat) → (Nat → Nat → Nat) → List Nat
  | [], _, _ => []
  | m :: ms, p, v => tab (v m) (p m) ++ layout ms p v

private theorem layout_mem {ms : List Nat} {p : Nat → Nat} {v : Nat → Nat → Nat} {x : Nat} :
    x ∈ layout ms p v ↔ ∃ m ∈ ms, ∃ j, j < p m ∧ x = v m j := by
  induction ms with
  | nil => simp [layout]
  | cons m ms ih =>
    rw [layout, List.mem_append, tab_mem, ih]
    constructor
    · rintro (h | ⟨n,hn,h⟩)
      · exact ⟨m, by simp, h⟩
      · exact ⟨n, List.mem_cons_of_mem _ hn, h⟩
    · rintro ⟨n,hn,h⟩
      rcases List.mem_cons.mp hn with he | he
      · subst n
        exact Or.inl h
      · exact Or.inr ⟨n,he,h⟩

private theorem layout_length (ms : List Nat) (p : Nat → Nat) (v : Nat → Nat → Nat) :
    (layout ms p v).length = tally ms p := by
  have ht : ∀ (f : Nat → Nat) (r : Nat), (tab f r).length = r := by
    intro f r
    induction r with
    | zero => rfl
    | succ r ih => simp only [tab, List.length_cons, ih]
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [layout, List.length_append, ht, ih, tally]

private theorem layout_mass (ms : List Nat) (p : Nat → Nat) (v : Nat → Nat → Nat) :
    mass (layout ms p v) = tally ms (fun m => accum (v m) (p m)) := by
  have ht : ∀ (f : Nat → Nat) (r : Nat), mass (tab f r) = accum f r := by
    intro f r
    induction r with
    | zero => rfl
    | succ r ih => rw [tab, mass, ih, accum, Nat.add_comm]
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [layout, mass_append, ht, ih, tally]

private theorem tab_prim {f : Nat → Nat} {r : Nat} (hp : ∀ i, i < r → 0 < f i)
    (hd : ∀ i j, i < r → j < r → f i ∣ f j → i = j) : Primitive (tab f r) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨hp r (by omega), ?_, ih (fun i hi => hp i (by omega))
      (fun i j hi hj => hd i j (by omega) (by omega))⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := tab_mem.mp hy
    constructor
    · intro h
      have := hd r i (by omega) (by omega) h
      omega
    · intro h
      have := hd i r (by omega) (by omega) h
      omega

private theorem layout_prim {ms : List Nat} {p : Nat → Nat} {v : Nat → Nat → Nat}
    (hn : ms.Nodup) (hp : ∀ m ∈ ms, ∀ i, i < p m → 0 < v m i)
    (hd : ∀ m ∈ ms, ∀ n ∈ ms, ∀ i j, i < p m → j < p n →
        v m i ∣ v n j → m = n ∧ i = j) :
    Primitive (layout ms p v) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := List.nodup_cons.mp hn
    have h0 : m ∈ m :: ms := by simp
    rw [layout]
    apply prim_append
    · exact tab_prim (hp m h0) (fun i j hi hj h => (hd m h0 m h0 i j hi hj h).2)
    · exact ih ht (fun n h => hp n (List.mem_cons_of_mem _ h))
        (fun n h l h' => hd n (List.mem_cons_of_mem _ h) l (List.mem_cons_of_mem _ h'))
    · intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := tab_mem.mp hx
      obtain ⟨n,hn,j,hj,rfl⟩ := layout_mem.mp hy
      have h1 : n ∈ m :: ms := List.mem_cons_of_mem _ hn
      have hne : m ≠ n := fun he => hm (he.symm ▸ hn)
      exact ⟨fun h => hne (hd m h0 n h1 i j hi hj h).1,
             fun h => hne (hd n h1 m h0 j i hj hi h).1.symm⟩

def entry (m u v : Nat) := m * 2^u * 3^v

def canonical (p : Nat → Nat) (m j : Nat) := entry m (p m - 1 - j) j

/- The elementary factorization input for the chosen row labels. -/
def Labels (ms : List Nat) : Prop :=
  ms.Nodup ∧ (∀ m ∈ ms, m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 11 ∨ 13 ≤ m) ∧
  (∀ m ∈ ms, ∀ n ∈ ms, ∀ u v x y, entry m u v ∣ entry n x y →
    (m = n ∨ 5*m ≤ n) ∧ u ≤ x ∧ v ≤ y)

private theorem row_formula (m r : Nat) :
    rowCost m r + m * 2^r = m * 3^r := by
  unfold rowCost
  induction r with
  | zero => simp [accum]
  | succ r ih =>
    have h := congrArg (fun x => m * x) (coef_formula r)
    change m * (coef r + 2^r) = m * (2 * 3^r) at h
    rw [Nat.mul_add, Nat.mul_left_comm m 2] at h
    rw [accum, weight, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega

private theorem canonical_row (p : Nat → Nat) (m : Nat) :
    accum (canonical p m) (p m) = rowCost m (p m) := by
  have partialSum : ∀ j, j ≤ p m →
      accum (canonical p m) j + m * 2^(p m) = entry m (p m - j) j := by
    intro j hj
    induction j with
    | zero => simp [accum, entry]
    | succ j ih =>
      have hi := ih (by omega)
      have hs : p m - j = (p m - 1 - j) + 1 := by omega
      have hs' : p m - (j+1) = p m - 1 - j := by omega
      rw [hs] at hi
      have h2 : entry m (p m - 1 - j + 1) j = 2 * canonical p m j := by
        unfold canonical entry
        rw [Nat.pow_succ]
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      have h3 : entry m (p m - 1 - j) (j+1) = 3 * canonical p m j := by
        unfold canonical entry
        rw [Nat.pow_succ]
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [h2] at hi
      rw [accum, hs', h3]
      omega
  have ht := partialSum (p m) (Nat.le_refl _)
  simp only [entry, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at ht
  have := row_formula m (p m)
  omega

theorem canonical_mass (ms : List Nat) (p : Nat → Nat) :
    mass (layout ms p (canonical p)) = cost ms p := by
  rw [layout_mass]
  simp only [canonical_row, cost]

private theorem row_drop {ms : List Nat} {p : Nat → Nat} (hs : Stable ms p)
    {m n : Nat} (hm : m ∈ ms) (hn : n ∈ ms) (hle : 5*m ≤ n) (hp : 0 < p n) :
    p n < p m := by
  by_cases h : p n < p m
  · exact h
  have h1 := hs n hn m hm (p n - 1) (p n) (by omega) (by omega)
  have h2 := weight_step m (p n - 1)
  rw [show p n - 1 + 1 = p n by omega] at h2
  have h3 : 5 * weight m (p n - 1) ≤ weight n (p n - 1) := by
    unfold weight
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hle
  omega

def StrictRows (ms : List Nat) (p : Nat → Nat) : Prop :=
  ∀ m ∈ ms, ∀ n ∈ ms, 5*m ≤ n → 0 < p n → p n < p m

theorem strict_primitive {ms : List Nat} {p : Nat → Nat}
    (hl : Labels ms) (hs : StrictRows ms p) : Primitive (layout ms p (canonical p)) := by
  apply layout_prim hl.1
  · intro m hm i _
    have hm' := hl.2.1 m hm
    unfold canonical entry
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  · intro m hm n hn i j hi hj h
    obtain ⟨he,hu,hv⟩ := hl.2.2 m hm n hn _ _ _ _ h
    rcases he with he | he
    · subst n
      exact ⟨rfl, by omega⟩
    · have := hs m hm n hn he (by omega)
      omega

theorem canonical_primitive {ms : List Nat} {p : Nat → Nat}
    (hl : Labels ms) (hs : Stable ms p) : Primitive (layout ms p (canonical p)) :=
  strict_primitive hl (fun _ hm _ hn => row_drop hs hm hn)

private theorem apart16 {y : Nat} (h : apart 8 y) : apart 16 y := by
  constructor
  · exact fun hd => h.1 (Nat.dvd_trans (by decide : 8 ∣ 16) hd)
  · intro hd
    have hy := Nat.le_of_dvd (by decide : 0 < 16) hd
    have cases16 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨
        y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14 ∨
        y = 15 ∨ y = 16 := by omega
    have bad : ¬ (apart 8 y ∧ y ∣ 16) := by
      rcases cases16 with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;>
        subst y <;> unfold apart <;> decide
    exact bad ⟨h,hd⟩

theorem replace_eight {xs : List Nat} (h : Primitive xs) (he : 8 ∈ xs) :
    ∃ ys, Primitive ys ∧ ys.length = xs.length ∧ mass ys = mass xs + 8 ∧
      ∀ y ∈ ys, y = 16 ∨ y ∈ xs := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    obtain ⟨hx,ha,ht⟩ := h
    rcases List.mem_cons.mp he with he | he
    · subst x
      refine ⟨16 :: xs, ⟨by decide, fun y hy => apart16 (ha y hy), ht⟩,
        rfl, by simp only [mass]; omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (List.mem_cons_of_mem _ hy)
    · obtain ⟨ys,hp,hl,hm,hsub⟩ := ih ht he
      refine ⟨x :: ys, ⟨hx,?_,hp⟩, by simp only [List.length_cons, hl],
        by simp only [mass, hm]; omega, ?_⟩
      · intro y hy
        rcases hsub y hy with hy' | hy'
        · subst y
          have h8 := ha 8 he
          have h16 := apart16 (y := x) ⟨h8.2,h8.1⟩
          exact ⟨h16.2,h16.1⟩
        · exact ha y hy'
      · intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · exact Or.inr (List.mem_cons.mpr (Or.inl hy))
        · rcases hsub y hy with hy' | hy'
          · exact Or.inl hy'
          · exact Or.inr (List.mem_cons_of_mem _ hy')

def raised (p : Nat → Nat) (z : Nat → Nat → Nat) (m j : Nat) :=
  canonical p m j + canonical p m j * z m j

/- One representation assumption. No optimality or cost conclusion is
   included. z m j is the excess multiplier of an actual part. -/
def Encoded (ms : List Nat) (N : Nat) : Prop :=
  ∀ xs, Primitive xs → mass xs ≤ N →
    ∃ p z, xs.Perm (layout ms p (raised p z))

def surcharge (ms : List Nat) (p : Nat → Nat) (z : Nat → Nat → Nat) :=
  tally ms (fun m => accum (fun j => canonical p m j * z m j) (p m))

theorem raised_mass (ms : List Nat) (p : Nat → Nat) (z : Nat → Nat → Nat) :
    mass (layout ms p (raised p z)) = cost ms p + surcharge ms p z := by
  have add : ∀ m r, accum (raised p z m) r =
      accum (canonical p m) r + accum (fun j => canonical p m j * z m j) r := by
    intro m r
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [accum, ih, raised]
      omega
  rw [layout_mass]
  unfold cost surcharge
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [tally, add, canonical_row, ih, tally, tally]
    omega

theorem budget_upper {ms : List Nat} {a : Nat → Nat} {N next j : Nat}
    (hr : Encoded ms N) (hc : Cut ms a next) (hn : N < cost ms a + next)
    (ha : Attains N j) : j ≤ tally ms a := by
  obtain ⟨_,xs,hp,hl,hm⟩ := ha
  obtain ⟨p,z,hperm⟩ := hr xs hp (by omega)
  have ht := hperm.length_eq
  rw [layout_length] at ht
  have hv := perm_mass hperm
  rw [raised_mass] at hv
  by_cases hj : j ≤ tally ms a
  · exact hj
  have hle := Nat.mul_le_mul_left next (show tally ms a + 1 ≤ tally ms p by omega)
  rw [Nat.mul_succ] at hle
  have := balance hc p
  omega

private theorem entry_lb {m u v m' u' v' : Nat}
    (hm : m' ≤ m) (hu : u' ≤ u) (hv : v' ≤ v) :
    entry m' u' v' ≤ entry m u v :=
  Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) hu))
    (Nat.pow_le_pow_right (by decide) hv)

private theorem forced_rows {ms : List Nat} {a p : Nat → Nat} {b e : Nat}
    (h : Cut ms a b) (hc : tally ms p = tally ms a) (he : cost ms p = cost ms a + e)
    (hb : 121 ≤ b) (hd : e ≤ 11) :
    ∀ m ∈ ms, ∀ j, weight m j < 110 → j < p m := by
  obtain ⟨l,u,hu,hb'⟩ := bounds h hc he
  intro m hm j hj
  by_cases h' : j < p m
  · exact h'
  have := (hb' m hm j).2 (by omega)
  omega

private theorem entry_gap {ms : List Nat} {p : Nat → Nat}
    (hl : Labels ms) (hf : ∀ m ∈ ms, ∀ j, weight m j < 110 → j < p m)
    {m : Nat} (hm : m ∈ ms) (j : Nat) :
    12 ≤ canonical p m j ∨ (p 1 = 4 ∧ canonical p m j = 8) := by
  have lower : ∀ r s t, r ≤ m → s ≤ p m - 1 - j → t ≤ j →
      12 ≤ entry r s t → 12 ≤ canonical p m j :=
    fun _ _ _ hr hs ht h => Nat.le_trans h (entry_lb hr hs ht)
  rcases hl.2.1 m hm with hm' | hm' | hm' | hm' | hm'
  · subst m
    have h1 := hf 1 hm 3 (by decide)
    by_cases hj : 3 ≤ j
    · exact Or.inl (lower 1 0 3 (by omega) (by omega) hj (by decide))
    by_cases hj' : 2 ≤ j
    · exact Or.inl (lower 1 1 2 (by omega) (by omega) hj' (by decide))
    by_cases hj'' : 1 ≤ j
    · exact Or.inl (lower 1 2 1 (by omega) (by omega) hj'' (by decide))
    by_cases hr : p 1 = 4
    · right
      refine ⟨hr, ?_⟩
      rw [canonical, hr, show j = 0 by omega]
      rfl
    · exact Or.inl (lower 1 4 0 (by omega) (by omega) (by omega) (by decide))
  · subst m
    have h5 := hf 5 hm 2 (by decide)
    by_cases hj : 1 ≤ j
    · exact Or.inl (lower 5 0 1 (by omega) (by omega) hj (by decide))
    · exact Or.inl (lower 5 2 0 (by omega) (by omega) (by omega) (by decide))
  · subst m
    have h7 := hf 7 hm 2 (by decide)
    by_cases hj : 1 ≤ j
    · exact Or.inl (lower 7 0 1 (by omega) (by omega) hj (by decide))
    · exact Or.inl (lower 7 2 0 (by omega) (by omega) (by omega) (by decide))
  · subst m
    have h11 := hf 11 hm 1 (by decide)
    by_cases hj : 1 ≤ j
    · exact Or.inl (lower 11 0 1 (by omega) (by omega) hj (by decide))
    · exact Or.inl (lower 11 1 0 (by omega) (by omega) (by omega) (by decide))
  · exact Or.inl (lower 13 0 0 hm' (by omega) (by omega) (by decide))

private def Gap (r d : Nat) : Prop := d = 0 ∨ (r = 4 ∧ d = 8) ∨ 12 ≤ d

private theorem gap_add {r x y : Nat} (hx : Gap r x) (hy : Gap r y) : Gap r (x+y) := by
  unfold Gap at *
  omega

private theorem gap_mul {r x : Nat} (h : 12 ≤ x ∨ (r = 4 ∧ x = 8)) (z : Nat) :
    Gap r (x*z) := by
  induction z with
  | zero => exact Or.inl (Nat.mul_zero _)
  | succ z ih =>
    rw [Nat.mul_succ]
    exact gap_add ih (by unfold Gap; omega)

theorem small_surcharge {ms : List Nat} {a p : Nat → Nat} {b e : Nat}
    (hl : Labels ms) (h : Cut ms a b) (hc : tally ms p = tally ms a)
    (he : cost ms p = cost ms a + e) (hb : 121 ≤ b) (hd : e ≤ 11)
    (z : Nat → Nat → Nat) (hz : surcharge ms p z ≤ 11) :
    surcharge ms p z = 0 ∨ (p 1 = 4 ∧ surcharge ms p z = 8) := by
  have hf := forced_rows h hc he hb hd
  have hrow : ∀ m ∈ ms, ∀ r, Gap (p 1) (accum (fun j => canonical p m j * z m j) r) := by
    intro m hm r
    induction r with
    | zero => exact Or.inl rfl
    | succ r ih =>
      rw [accum]
      exact gap_add ih (gap_mul (entry_gap hl hf hm r) (z m r))
  have allRows : ∀ ns : List Nat, (∀ m ∈ ns, m ∈ ms) → Gap (p 1) (surcharge ns p z) := by
    intro ns hns
    induction ns with
    | nil => exact Or.inl rfl
    | cons m ns ih =>
      exact gap_add (hrow m (hns m (by simp)) (p m))
        (ih (fun n hn => hns n (List.mem_cons_of_mem _ hn)))
  have hg := allRows ms (fun _ hmem => hmem)
  unfold Gap at hg
  omega

/- A radius of 11 includes 23 integer weights. The second branch fixes the
   final length of the whole first row, including its unchanged slots. -/
def Test (ms : List Nat) (a : Nat → Nat) (b d : Nat) : Prop :=
  ∃ p, Window ms a p b 11 ∧ tally ms p = tally ms a ∧
    (cost ms p = cost ms a + d ∨
     (8 ≤ d ∧ p 1 = 4 ∧ cost ms p + 8 = cost ms a + d))

theorem stable_attains {ms : List Nat} {p : Nat → Nat} {n k : Nat}
    (hl : Labels ms) (hs : Stable ms p) (hk : 2 ≤ k) (hc : tally ms p = k)
    (he : cost ms p = n) : Attains n k :=
  ⟨hk,layout ms p (canonical p),canonical_primitive hl hs,
    (layout_length _ _ _).trans hc,(canonical_mass _ _).trans he⟩

theorem small_iff {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hl : Labels ms) (hone : 1 ∈ ms) (hr : Encoded ms (cost ms a + d))
    (h : Cut ms a b) (hk : 2 ≤ tally ms a) (hb : 121 ≤ b) (hd : d ≤ 11) :
    Attains (cost ms a + d) (tally ms a) ↔ Test ms a b d := by
  constructor
  · rintro ⟨_,xs,hp,hlen,hm⟩
    obtain ⟨p,z,hperm⟩ := hr xs hp (by omega)
    have ht := hperm.length_eq
    rw [layout_length] at ht
    have hc : tally ms p = tally ms a := ht.symm.trans hlen
    have hv := perm_mass hperm
    rw [raised_mass] at hv
    have hmin := cheapest h (Nat.le_of_eq hc.symm)
    let e := cost ms p - cost ms a
    have he : cost ms p = cost ms a + e := by unfold e; omega
    have hw := (transfer h hc he).1
    refine ⟨p, ?_, hc, ?_⟩
    · intro m hmem j hj
      obtain ⟨hx,hy⟩ := hw m hmem j hj
      omega
    · rcases small_surcharge hl h hc he hb (by omega) z (by omega) with hz | ⟨h1,hz⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega,h1,by omega⟩
  · rintro ⟨p,_,hc,ht⟩
    rcases ht with he | ⟨h8,h1,he⟩
    · exact stable_attains hl ((transfer h hc he).2 (by omega)) hk hc he
    · have he' : cost ms p = cost ms a + (d-8) := by omega
      have hs := (transfer h hc he').2 (by omega)
      have hm : 8 ∈ layout ms p (canonical p) := by
        apply layout_mem.mpr
        refine ⟨1,hone,0,by omega,?_⟩
        rw [canonical, h1]
        rfl
      obtain ⟨ys,hp,hlen,hsum,_⟩ := replace_eight (canonical_primitive hl hs) hm
      rw [layout_length, hc] at hlen
      rw [canonical_mass, he] at hsum
      exact ⟨hk,ys,hp,hlen,hsum⟩

/- The arithmetic finite check for 12,...,24 may supply just row profiles.
   Primitivity is a consequence, not an input to that check. -/
def Middle (ms : List Nat) (a : Nat → Nat) : Prop :=
  ∀ d : Nat, 12 ≤ d → d ≤ 24 →
    ∃ p, tally ms p = tally ms a ∧ cost ms p = cost ms a + d

theorem middle_attains {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hl : Labels ms) (h : Cut ms a b) (hk : 2 ≤ tally ms a)
    (hb : 121 ≤ b) (hm : Middle ms a) (lo : 12 ≤ d) (hi : d ≤ 24) :
    Attains (cost ms a + d) (tally ms a) := by
  obtain ⟨p,hc,he⟩ := hm d lo hi
  exact stable_attains hl ((transfer h hc he).2 (by omega)) hk hc he

/- In a large adjustment only column zero can lose slots. All selected
   weights stay below 5b/4. These two facts suffice for strict row sizes. -/
def Band (ms : List Nat) (p : Nat → Nat) (b : Nat) : Prop :=
  ∀ m ∈ ms, ∀ j, (j < p m → 4 * weight m j < 5*b) ∧
    (1 ≤ j → p m ≤ j → b ≤ weight m j)

theorem band_strict {ms : List Nat} {p : Nat → Nat} {b : Nat}
    (h : Band ms p b) : StrictRows ms p := by
  intro m hm n hn hmn hp
  have h1 := (h n hn (p n - 1)).1 (by omega)
  have h2 := weight_step m (p n - 1)
  rw [show p n - 1 + 1 = p n by omega] at h2
  have h3 : 5 * weight m (p n - 1) ≤ weight n (p n - 1) := by
    unfold weight
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hmn
  by_cases he : p m ≤ p n
  · have := (h m hm (p n)).2 hp he
    omega
  · omega

private theorem cut_band {ms : List Nat} {a : Nat → Nat} {b : Nat}
    (h : Cut ms a b) (hb : 0 < b) : Band ms a b := by
  intro m hm j
  obtain ⟨hl,hr⟩ := h m hm j
  exact ⟨fun hj => by have := hl hj; omega, fun _ => hr⟩

private def put (p : Nat → Nat) (x r m : Nat) := if m = x then r else p m

private theorem tally_congr {ms : List Nat} {f g : Nat → Nat}
    (h : ∀ m ∈ ms, f m = g m) : tally ms f = tally ms g := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [tally, tally, h m (by simp), ih (fun n hn => h n (List.mem_cons_of_mem _ hn))]

private theorem tally_put {ms : List Nat} {x : Nat} (hn : ms.Nodup) (hx : x ∈ ms)
    (p : Nat → Nat) (r : Nat) (f : Nat → Nat → Nat) :
    tally ms (fun m => f m (put p x r m)) + f x (p x) =
    tally ms (fun m => f m (p m)) + f x r := by
  induction ms with
  | nil => simp at hx
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := List.nodup_cons.mp hn
    rw [tally,tally]
    by_cases he : m = x
    · subst m
      have htail : tally ms (fun i => f i (put p x r i)) = tally ms (fun i => f i (p i)) := by
        apply tally_congr
        intro i hi
        have ne : i ≠ x := fun h => hm (h ▸ hi)
        simp [put, ne]
      rw [htail, show put p x r x = r by simp [put]]
      omega
    · have ht' : x ∈ ms := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      have := ih ht ht'
      rw [show put p x r m = p m by simp [put, he]]
      omega

private theorem wzero (m : Nat) : weight m 0 = m := by simp [weight, coef]
private theorem wone (m : Nat) : weight m 1 = m * 4 := by
  exact congrArg (fun k => m * k) (show coef 1 = 4 by decide)

private theorem singleton_row {ms : List Nat} {a : Nat → Nat} {b m : Nat}
    (h : Cut ms a b) (hm : m ∈ ms) (lo : b < 4*m) (hi : m < b) : a m = 1 := by
  have h0 := (h m hm 0).2
  have h1 := (h m hm 1).1
  rw [wzero] at h0
  rw [wone] at h1
  omega

private theorem empty_row {ms : List Nat} {a : Nat → Nat} {b m : Nat}
    (h : Cut ms a b) (hm : m ∈ ms) (lo : b < m) : a m = 0 := by
  have h0 := (h m hm 0).1
  rw [wzero] at h0
  omega

private def Move (ms : List Nat) (a : Nat → Nat) (b s x y : Nat) : Prop :=
  x ∈ ms ∧ y ∈ ms ∧ x ≠ y ∧ a x = 1 ∧
  weight y (a y) = x + s ∧ 4 * weight y (a y) < 5*b

private theorem perform {ms : List Nat} {a : Nat → Nat} {b s x y : Nat}
    (hn : ms.Nodup) (h : Band ms a b) (hm : Move ms a b s x y) :
    ∃ p, tally ms p = tally ms a ∧ cost ms p = cost ms a + s ∧ Band ms p b ∧
      ∀ m, m ≠ x → m ≠ y → p m = a m := by
  obtain ⟨hx,hy,hne,hx1,hyc,hyb⟩ := hm
  let q := put a x 0
  let p := put q y (a y + 1)
  have hq : q y = a y := by simp [q, put, Ne.symm hne]
  have hpx : p x = 0 := by simp [p, q, put, hne]
  have hpy : p y = a y + 1 := by simp [p, put]
  have hrest : ∀ m, m ≠ x → m ≠ y → p m = a m := by
    intro m hmx hmy
    simp [p, q, put, hmx, hmy]
  refine ⟨p, ?_, ?_, ?_, hrest⟩
  · have ht := tally_put hn hx a 0 (fun _ t => t)
    have hu := tally_put hn hy q (a y + 1) (fun _ t => t)
    change tally ms q + a x = tally ms a + 0 at ht
    change tally ms p + q y = tally ms q + (a y + 1) at hu
    omega
  · have ht := tally_put hn hx a 0 rowCost
    have hu := tally_put hn hy q (a y + 1) rowCost
    change cost ms q + rowCost x (a x) = cost ms a + rowCost x 0 at ht
    change cost ms p + rowCost y (q y) = cost ms q + rowCost y (a y + 1) at hu
    have hr : rowCost x 1 = x := by simp [rowCost, accum, wzero]
    have hs : rowCost y (a y + 1) = rowCost y (a y) + weight y (a y) := rfl
    rw [hx1, hr, show rowCost x 0 = 0 by rfl] at ht
    rw [hq, hs] at hu
    omega
  · intro m hmem j
    by_cases hmx : m = x
    · subst m
      rw [hpx]
      exact ⟨fun hj => by omega, fun hj _ => (h x hx j).2 hj (by omega)⟩
    by_cases hmy : m = y
    · subst m
      rw [hpy]
      constructor
      · intro hj
        by_cases he : j = a y
        · subst j
          exact hyb
        · exact (h y hy j).1 (by omega)
      · intro hj hj'
        exact (h y hy j).2 hj (by omega)
    rw [hrest m hmx hmy]
    exact h m hmem j

/- Availability of row labels in a bounded range; no slot selection is
   required in this hypothesis. -/
def Supply (ms : List Nat) (b : Nat) : Prop :=
  ∀ m : Nat, (m % 6 = 1 ∨ m % 6 = 5) → 4*m < 5*b → m ∈ ms

private theorem avoid_three (v a c d : Nat) :
    ∃ y, v ≤ y ∧ y ≤ v + 18 ∧ y % 6 = v % 6 ∧ y ≠ a ∧ y ≠ c ∧ y ≠ d := by
  by_cases h : v ≠ a ∧ v ≠ c ∧ v ≠ d
  · exact ⟨v, by omega, by omega, rfl, h⟩
  by_cases h' : v+6 ≠ a ∧ v+6 ≠ c ∧ v+6 ≠ d
  · exact ⟨v+6, by omega, by omega, by omega, h'⟩
  by_cases h'' : v+12 ≠ a ∧ v+12 ≠ c ∧ v+12 ≠ d
  · exact ⟨v+12, by omega, by omega, by omega, h''⟩
  exact ⟨v+18, by omega, by omega, by omega, by omega⟩

private theorem residue (b s : Nat) :
    ∃ v, b < v ∧ v ≤ b + 6 ∧
      ((s % 3 = 1 ∧ v % 6 = 5) ∨ (s % 3 ≠ 1 ∧ v % 6 = 1)) := by
  by_cases he : s % 3 = 1
  · refine ⟨6*((b+1)/6)+5, by omega, by omega, Or.inl ⟨he,by omega⟩⟩
  · refine ⟨6*((b+5)/6)+1, by omega, by omega, Or.inr ⟨he,by omega⟩⟩

private theorem even_move {ms : List Nat} {a : Nat → Nat} {b s : Nat}
    (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (lo : 25 ≤ s) (hi : 4*s ≤ 3*b) (he : s % 2 = 0)
    (x₀ y₀ : Nat) (hx₀ : x₀ < b) :
    ∃ x y, Move ms a b s x y ∧ x < b ∧ x ≠ x₀ ∧ x ≠ y₀ ∧ y ≠ x₀ ∧ y ≠ y₀ := by
  obtain ⟨v,hv,hv',hr⟩ := residue b s
  obtain ⟨y,hy,hy',hyr,h1,h2,h3⟩ := avoid_three v (x₀+s) (y₀+s) y₀
  let x := y - s
  have hxy : x + s = y := by unfold x; omega
  have hx : x < b := by omega
  have hyb : b < y := by omega
  have hxr : x % 6 = 1 ∨ x % 6 = 5 := by omega
  have hxm := hs x hxr (by omega)
  have hym := hs y (by omega) (by omega)
  have hx1 := singleton_row h hxm (by omega) hx
  have hy0 := empty_row h hym hyb
  refine ⟨x,y,⟨hxm,hym,by omega,hx1,?_,?_⟩,hx,by omega,by omega,by omega,h3⟩
  · rw [hy0, wzero, hxy]
  · rw [hy0, wzero]
    omega

private theorem one_move {ms : List Nat} {a : Nat → Nat} {b s : Nat}
    (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (lo : 25 ≤ s) (hi : 4*s ≤ 3*b) :
    ∃ x y, Move ms a b s x y ∧ x < b := by
  by_cases he : s % 2 = 0
  · obtain ⟨x,y,hm,hx,_⟩ := even_move h hs hb lo hi he 0 0 (by omega)
    exact ⟨x,y,hm,hx⟩
  obtain ⟨y,hy,hy',hr⟩ := residue (b/4) s
  let x := 4*y - s
  have hxy : x + s = 4*y := by unfold x; omega
  have hx : x < b := by omega
  have hxr : x % 6 = 1 ∨ x % 6 = 5 := by omega
  have hxm := hs x hxr (by omega)
  have hym := hs y (by omega) (by omega)
  have hx1 := singleton_row h hxm (by omega) hx
  have hy1 := singleton_row h hym (by omega) (by omega)
  refine ⟨x,y,⟨hxm,hym,by omega,hx1,?_,?_⟩,hx⟩
  · rw [hy1, wone]
    omega
  · rw [hy1, wone]
    omega

theorem split_gain {b d : Nat} (hb : 121 ≤ b) (lo : 3*b < 4*d) (hi : d ≤ b+15) :
    ∃ s t, s+t = d ∧ 25 ≤ s ∧ 4*s ≤ 3*b ∧ 25 ≤ t ∧ 4*t ≤ 3*b ∧ t % 2 = 0 := by
  exact ⟨d-2*(d/4),2*(d/4),by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem large_profile {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hn : ms.Nodup) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (lo : 25 ≤ d) (hi : d ≤ b+15) :
    ∃ p, tally ms p = tally ms a ∧ cost ms p = cost ms a + d ∧ Band ms p b := by
  have ha := cut_band h (by omega)
  by_cases hsmall : 4*d ≤ 3*b
  · obtain ⟨x,y,hm,_⟩ := one_move h hs hb lo hsmall
    obtain ⟨p,hc,hv,hp,_⟩ := perform hn ha hm
    exact ⟨p,hc,hv,hp⟩
  obtain ⟨s,t,he,ls,us,lt,ut,ht⟩ := split_gain hb (by omega : 3*b < 4*d) hi
  obtain ⟨x,y,hm,hx⟩ := one_move h hs hb ls us
  obtain ⟨u,v,hm',_,hux,huy,hvx,hvy⟩ := even_move h hs hb lt ut ht x y hx
  obtain ⟨p,hc,hv,hp,hrest⟩ := perform hn ha hm
  have hm'' : Move ms p b t u v := by
    unfold Move
    rw [hrest u hux huy, hrest v hvx hvy]
    exact hm'
  obtain ⟨q,hcq,hvq,hq,_⟩ := perform hn hp hm''
  exact ⟨q,hcq.trans hc,by omega,hq⟩

theorem large_attains {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hl : Labels ms) (h : Cut ms a b) (hs : Supply ms b) (hk : 2 ≤ tally ms a)
    (hb : 121 ≤ b) (lo : 25 ≤ d) (hi : d ≤ b+15) :
    Attains (cost ms a + d) (tally ms a) := by
  obtain ⟨p,hc,he,hp⟩ := large_profile hl.1 h hs hb lo hi
  exact ⟨hk,layout ms p (canonical p),strict_primitive hl (band_strict hp),
    (layout_length _ _ _).trans hc,(canonical_mass _ _).trans he⟩

/- At a tie the two columns used below must be occupied if their weight
   equals b. This separate hypothesis isolates the uniqueness issue. -/
def Boundary (ms : List Nat) (a : Nat → Nat) (b : Nat) : Prop :=
  ∀ m ∈ ms, ∀ j, j ≤ 1 → weight m j = b → j < a m

private abbrev Eligible (w : Nat) : Prop :=
  w % 6 = 1 ∨ w % 6 = 5 ∨ w % 24 = 4 ∨ w % 24 = 20

private abbrev Bridge (b i j : Nat) : Prop :=
  i ≤ 23 ∧ 1 ≤ j ∧ j ≤ 24 ∧ Eligible (b-i) ∧ Eligible (b+j)

private def Plan (b d : Nat) : Prop :=
  (∃ i j, Bridge b i j ∧ d = i+j) ∨
  (∃ i j k l, Bridge b i j ∧ Bridge b k l ∧ i ≠ k ∧ j ≠ l ∧ d = i+j+(k+l))

private def idx (w : Nat) := if w % 2 = 0 then w/4 else w
private def col (w : Nat) := if w % 2 = 0 then 1 else 0

private theorem id_cases {w : Nat} (hw : Eligible w) :
    (idx w % 6 = 1 ∨ idx w % 6 = 5) ∧
    ((col w = 0 ∧ w = idx w) ∨ (col w = 1 ∧ w = 4 * idx w)) := by
  unfold Eligible at hw
  by_cases he : w % 2 = 0
  · have hi : idx w = w/4 := by simp [idx, he]
    have hc : col w = 1 := by simp [col, he]
    rw [hi]
    refine ⟨?_, Or.inr ⟨hc, ?_⟩⟩
    · rcases hw with h | h | h | h
      · omega
      · omega
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · omega
  · have hi : idx w = w := by simp [idx, he]
    have hc : col w = 0 := by simp [col, he]
    rw [hi]
    exact ⟨by omega, Or.inl ⟨hc,rfl⟩⟩

private theorem idx_ne {b w v : Nat} (hb : 121 ≤ b)
    (hw : Eligible w) (hv : Eligible v)
    (lw : b ≤ w+23) (uw : w ≤ b+24) (lv : b ≤ v+23) (uv : v ≤ b+24)
    (hne : w ≠ v) : idx w ≠ idx v := by
  have hw' := (id_cases hw).2
  have hv' := (id_cases hv).2
  omega

private theorem slot_data {ms : List Nat} {b w : Nat}
    (hs : Supply ms b) (hb : 121 ≤ b) (hw : Eligible w)
    (lw : b ≤ w+23) (uw : w ≤ b+24) :
    idx w ∈ ms ∧ col w ≤ 1 ∧ weight (idx w) (col w) = w ∧
      b < weight (idx w) (col w + 1) ∧ (col w = 1 → idx w < b) := by
  obtain ⟨h1,h2⟩ := id_cases hw
  refine ⟨hs _ h1 (by omega), by omega, ?_, ?_, by omega⟩
  · rcases h2 with ⟨hc,hv⟩ | ⟨hc,hv⟩
    · rw [hc, wzero]
      exact hv.symm
    · rw [hc, wone]
      omega
  · rcases h2 with ⟨hc,hv⟩ | ⟨hc,hv⟩
    · rw [hc, wone]
      omega
    · have htwo : weight (idx w) 2 = idx w * 14 := rfl
      rw [hc, htwo]
      omega

private theorem bridge_exchange {ms : List Nat} {a p : Nat → Nat} {b i j : Nat}
    (hn : ms.Nodup) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ht : Boundary ms a b) (hm : Bridge b i j)
    (hx : p (idx (b-i)) = a (idx (b-i))) (hy : p (idx (b+j)) = a (idx (b+j))) :
    ∃ q, tally ms q = tally ms p ∧ cost ms q = cost ms p + (i+j) ∧
      ∀ m, m ≠ idx (b-i) → m ≠ idx (b+j) → q m = p m := by
  obtain ⟨hi,hj,hj',hxw,hyw⟩ := hm
  let x := idx (b-i)
  let y := idx (b+j)
  let r := col (b-i)
  let t := col (b+j)
  have hne : x ≠ y := idx_ne hb hxw hyw (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd1 : x ∈ ms ∧ r ≤ 1 ∧ weight x r = b-i ∧ b < weight x (r+1) ∧
      (r = 1 → x < b) := slot_data hs hb hxw (by omega) (by omega)
  have hd2 : y ∈ ms ∧ t ≤ 1 ∧ weight y t = b+j ∧ b < weight y (t+1) ∧
      (t = 1 → y < b) := slot_data hs hb hyw (by omega) (by omega)
  obtain ⟨hxm,hr,hw1,hn1,_⟩ := hd1
  obtain ⟨hym,ht',hw2,_,hfirst⟩ := hd2
  have hx1 : p x = r+1 := by
    have ho := (h x hxm r).2
    have hu := (h x hxm (r+1)).1
    have he := ht x hxm r hr
    change p x = a x at hx
    omega
  have hy1 : p y = t := by
    have hu := (h y hym t).1
    have ho := (h y hym 0).2
    rw [wzero] at ho
    change p y = a y at hy
    omega
  let u := put p x r
  let q := put u y (t+1)
  have huy : u y = t := by simp [u, put, Ne.symm hne, hy1]
  refine ⟨q,?_,?_,?_⟩
  · have h1 := tally_put hn hxm p r (fun _ z => z)
    have h2 := tally_put hn hym u (t+1) (fun _ z => z)
    change tally ms u + p x = tally ms p + r at h1
    change tally ms q + u y = tally ms u + (t+1) at h2
    omega
  · have h1 := tally_put hn hxm p r rowCost
    have h2 := tally_put hn hym u (t+1) rowCost
    change cost ms u + rowCost x (p x) = cost ms p + rowCost x r at h1
    change cost ms q + rowCost y (u y) = cost ms u + rowCost y (t+1) at h2
    have ex : rowCost x (r+1) = rowCost x r + weight x r := rfl
    have ey : rowCost y (t+1) = rowCost y t + weight y t := rfl
    rw [hx1, ex] at h1
    rw [huy, ey] at h2
    omega
  · intro m hmx hmy
    change m ≠ x at hmx
    change m ≠ y at hmy
    simp [q, u, put, hmx, hmy]

private theorem use_plan {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hn : ms.Nodup) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ht : Boundary ms a b) (hp : Plan b d) :
    ∃ p, tally ms p = tally ms a ∧ cost ms p = cost ms a + d := by
  rcases hp with ⟨i,j,hij,rfl⟩ | ⟨i,j,k,l,hij,hkl,hik,hjl,rfl⟩
  · obtain ⟨p,hc,hv,_⟩ := bridge_exchange (p := a) hn h hs hb ht hij rfl rfl
    exact ⟨p,hc,hv⟩
  · obtain ⟨p,hc,hv,hr⟩ := bridge_exchange (p := a) hn h hs hb ht hij rfl rfl
    obtain ⟨hi,hj,hj',hw,hy⟩ := hij
    obtain ⟨hk,hl,hl',hu,hv'⟩ := hkl
    have hx := hr (idx (b-k))
      (idx_ne hb hu hw (by omega) (by omega) (by omega) (by omega) (by omega))
      (idx_ne hb hu hy (by omega) (by omega) (by omega) (by omega) (by omega))
    have hy' := hr (idx (b+l))
      (idx_ne hb hv' hw (by omega) (by omega) (by omega) (by omega) (by omega))
      (idx_ne hb hv' hy (by omega) (by omega) (by omega) (by omega) (by omega))
    obtain ⟨q,hcq,hvq,_⟩ := bridge_exchange hn h hs hb ht
      (show Bridge b k l from ⟨hk,hl,hl',hu,hv'⟩) hx hy'
    exact ⟨q,hcq.trans hc,by omega⟩

private theorem lift_bridge {b i j : Nat} (hb : 121 ≤ b)
    (h : Bridge (b % 24 + 24) i j) : Bridge b i j := by
  obtain ⟨hi,hj,hj',hx,hy⟩ := h
  refine ⟨hi,hj,hj',?_,?_⟩
  · unfold Eligible at hx ⊢
    omega
  · unfold Eligible at hy ⊢
    omega


/- Explicit witnesses at representatives 24,...,47. Entries are offsets,
   not absolute weights. The same plan works 24 units farther along. -/
private theorem residue_cases {q : Nat} (h : q < 24) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 := by omega

private theorem plan12 {q : Nat} (hq : q < 24) : Plan (q+24) 12 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨7,5,by decide,rfl⟩
  · exact Or.inl ⟨8,4,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨7,5,by decide,rfl⟩
  · exact Or.inl ⟨8,4,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨7,5,by decide,rfl⟩
  · exact Or.inl ⟨8,4,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩
  · exact Or.inl ⟨7,5,by decide,rfl⟩
  · exact Or.inl ⟨8,4,by decide,rfl⟩
  · exact Or.inl ⟨5,7,by decide,rfl⟩
  · exact Or.inl ⟨0,12,by decide,rfl⟩

private theorem plan13 {q : Nat} (hq : q < 24) : Plan (q+24) 13 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨1,1,4,7,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨0,3,6,4,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨1,2,7,3,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨2,1,8,2,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inl ⟨0,13,by decide,rfl⟩
  · exact Or.inl ⟨1,12,by decide,rfl⟩
  · exact Or.inl ⟨2,11,by decide,rfl⟩
  · exact Or.inl ⟨0,13,by decide,rfl⟩
  · exact Or.inl ⟨4,9,by decide,rfl⟩
  · exact Or.inl ⟨5,8,by decide,rfl⟩
  · exact Or.inl ⟨6,7,by decide,rfl⟩
  · exact Or.inl ⟨4,9,by decide,rfl⟩
  · exact Or.inl ⟨5,8,by decide,rfl⟩
  · exact Or.inl ⟨6,7,by decide,rfl⟩
  · exact Or.inl ⟨10,3,by decide,rfl⟩
  · exact Or.inl ⟨11,2,by decide,rfl⟩
  · exact Or.inl ⟨12,1,by decide,rfl⟩
  · exact Or.inl ⟨10,3,by decide,rfl⟩
  · exact Or.inl ⟨11,2,by decide,rfl⟩
  · exact Or.inl ⟨12,1,by decide,rfl⟩
  · exact Or.inr ⟨0,3,1,9,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨1,2,2,8,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨2,1,3,7,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inr ⟨0,2,3,8,by decide,by decide,by decide,by decide,rfl⟩

private theorem plan14 {q : Nat} (hq : q < 24) : Plan (q+24) 14 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨7,7,by decide,rfl⟩
  · exact Or.inl ⟨8,6,by decide,rfl⟩
  · exact Or.inl ⟨9,5,by decide,rfl⟩
  · exact Or.inl ⟨4,10,by decide,rfl⟩
  · exact Or.inl ⟨5,9,by decide,rfl⟩
  · exact Or.inl ⟨0,14,by decide,rfl⟩
  · exact Or.inl ⟨7,7,by decide,rfl⟩
  · exact Or.inl ⟨8,6,by decide,rfl⟩
  · exact Or.inl ⟨9,5,by decide,rfl⟩
  · exact Or.inl ⟨4,10,by decide,rfl⟩
  · exact Or.inl ⟨5,9,by decide,rfl⟩
  · exact Or.inl ⟨0,14,by decide,rfl⟩
  · exact Or.inl ⟨7,7,by decide,rfl⟩
  · exact Or.inl ⟨8,6,by decide,rfl⟩
  · exact Or.inl ⟨9,5,by decide,rfl⟩
  · exact Or.inl ⟨4,10,by decide,rfl⟩
  · exact Or.inl ⟨5,9,by decide,rfl⟩
  · exact Or.inl ⟨0,14,by decide,rfl⟩
  · exact Or.inl ⟨7,7,by decide,rfl⟩
  · exact Or.inl ⟨8,6,by decide,rfl⟩
  · exact Or.inl ⟨9,5,by decide,rfl⟩
  · exact Or.inl ⟨4,10,by decide,rfl⟩
  · exact Or.inl ⟨5,9,by decide,rfl⟩
  · exact Or.inl ⟨0,14,by decide,rfl⟩

private theorem plan15 {q : Nat} (hq : q < 24) : Plan (q+24) 15 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨4,11,by decide,rfl⟩
  · exact Or.inl ⟨5,10,by decide,rfl⟩
  · exact Or.inl ⟨6,9,by decide,rfl⟩
  · exact Or.inl ⟨7,8,by decide,rfl⟩
  · exact Or.inl ⟨0,15,by decide,rfl⟩
  · exact Or.inl ⟨0,15,by decide,rfl⟩
  · exact Or.inl ⟨2,13,by decide,rfl⟩
  · exact Or.inl ⟨2,13,by decide,rfl⟩
  · exact Or.inl ⟨4,11,by decide,rfl⟩
  · exact Or.inl ⟨4,11,by decide,rfl⟩
  · exact Or.inl ⟨6,9,by decide,rfl⟩
  · exact Or.inl ⟨6,9,by decide,rfl⟩
  · exact Or.inl ⟨7,8,by decide,rfl⟩
  · exact Or.inl ⟨0,15,by decide,rfl⟩
  · exact Or.inl ⟨1,14,by decide,rfl⟩
  · exact Or.inl ⟨2,13,by decide,rfl⟩
  · exact Or.inl ⟨3,12,by decide,rfl⟩
  · exact Or.inl ⟨4,11,by decide,rfl⟩
  · exact Or.inl ⟨5,10,by decide,rfl⟩
  · exact Or.inl ⟨6,9,by decide,rfl⟩
  · exact Or.inl ⟨0,15,by decide,rfl⟩
  · exact Or.inl ⟨1,14,by decide,rfl⟩
  · exact Or.inl ⟨2,13,by decide,rfl⟩
  · exact Or.inl ⟨3,12,by decide,rfl⟩

private theorem plan16 {q : Nat} (hq : q < 24) : Plan (q+24) 16 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨5,11,by decide,rfl⟩
  · exact Or.inl ⟨0,16,by decide,rfl⟩
  · exact Or.inl ⟨7,9,by decide,rfl⟩
  · exact Or.inl ⟨8,8,by decide,rfl⟩
  · exact Or.inl ⟨0,16,by decide,rfl⟩
  · exact Or.inl ⟨4,12,by decide,rfl⟩
  · exact Or.inl ⟨5,11,by decide,rfl⟩
  · exact Or.inl ⟨0,16,by decide,rfl⟩
  · exact Or.inl ⟨7,9,by decide,rfl⟩
  · exact Or.inl ⟨8,8,by decide,rfl⟩
  · exact Or.inl ⟨9,7,by decide,rfl⟩
  · exact Or.inl ⟨7,9,by decide,rfl⟩
  · exact Or.inl ⟨8,8,by decide,rfl⟩
  · exact Or.inl ⟨0,16,by decide,rfl⟩
  · exact Or.inl ⟨7,9,by decide,rfl⟩
  · exact Or.inl ⟨8,8,by decide,rfl⟩
  · exact Or.inl ⟨9,7,by decide,rfl⟩
  · exact Or.inl ⟨4,12,by decide,rfl⟩
  · exact Or.inl ⟨5,11,by decide,rfl⟩
  · exact Or.inl ⟨0,16,by decide,rfl⟩
  · exact Or.inl ⟨7,9,by decide,rfl⟩
  · exact Or.inl ⟨8,8,by decide,rfl⟩
  · exact Or.inl ⟨9,7,by decide,rfl⟩
  · exact Or.inl ⟨4,12,by decide,rfl⟩

private theorem plan17 {q : Nat} (hq : q < 24) : Plan (q+24) 17 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨4,13,by decide,rfl⟩
  · exact Or.inl ⟨5,12,by decide,rfl⟩
  · exact Or.inl ⟨6,11,by decide,rfl⟩
  · exact Or.inl ⟨7,10,by decide,rfl⟩
  · exact Or.inl ⟨8,9,by decide,rfl⟩
  · exact Or.inl ⟨9,8,by decide,rfl⟩
  · exact Or.inl ⟨10,7,by decide,rfl⟩
  · exact Or.inl ⟨11,6,by decide,rfl⟩
  · exact Or.inl ⟨12,5,by decide,rfl⟩
  · exact Or.inl ⟨13,4,by decide,rfl⟩
  · exact Or.inl ⟨14,3,by decide,rfl⟩
  · exact Or.inl ⟨0,17,by decide,rfl⟩
  · exact Or.inl ⟨16,1,by decide,rfl⟩
  · exact Or.inl ⟨2,15,by decide,rfl⟩
  · exact Or.inl ⟨3,14,by decide,rfl⟩
  · exact Or.inl ⟨4,13,by decide,rfl⟩
  · exact Or.inl ⟨5,12,by decide,rfl⟩
  · exact Or.inl ⟨6,11,by decide,rfl⟩
  · exact Or.inl ⟨7,10,by decide,rfl⟩
  · exact Or.inl ⟨8,9,by decide,rfl⟩
  · exact Or.inl ⟨9,8,by decide,rfl⟩
  · exact Or.inl ⟨10,7,by decide,rfl⟩
  · exact Or.inl ⟨11,6,by decide,rfl⟩
  · exact Or.inl ⟨12,5,by decide,rfl⟩

private theorem plan18 {q : Nat} (hq : q < 24) : Plan (q+24) 18 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,17,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨2,16,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨1,17,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨2,16,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨1,17,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨2,16,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨1,17,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨2,16,by decide,rfl⟩
  · exact Or.inl ⟨9,9,by decide,rfl⟩
  · exact Or.inl ⟨0,18,by decide,rfl⟩

private theorem plan19 {q : Nat} (hq : q < 24) : Plan (q+24) 19 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨1,4,7,7,by decide,by decide,by decide,by decide,rfl⟩
  · exact Or.inl ⟨0,19,by decide,rfl⟩
  · exact Or.inl ⟨1,18,by decide,rfl⟩
  · exact Or.inl ⟨2,17,by decide,rfl⟩
  · exact Or.inl ⟨0,19,by decide,rfl⟩
  · exact Or.inl ⟨1,18,by decide,rfl⟩
  · exact Or.inl ⟨2,17,by decide,rfl⟩
  · exact Or.inl ⟨6,13,by decide,rfl⟩
  · exact Or.inl ⟨7,12,by decide,rfl⟩
  · exact Or.inl ⟨8,11,by decide,rfl⟩
  · exact Or.inl ⟨6,13,by decide,rfl⟩
  · exact Or.inl ⟨7,12,by decide,rfl⟩
  · exact Or.inl ⟨8,11,by decide,rfl⟩
  · exact Or.inl ⟨12,7,by decide,rfl⟩
  · exact Or.inl ⟨13,6,by decide,rfl⟩
  · exact Or.inl ⟨14,5,by decide,rfl⟩
  · exact Or.inl ⟨12,7,by decide,rfl⟩
  · exact Or.inl ⟨13,6,by decide,rfl⟩
  · exact Or.inl ⟨14,5,by decide,rfl⟩
  · exact Or.inl ⟨18,1,by decide,rfl⟩
  · exact Or.inl ⟨16,3,by decide,rfl⟩
  · exact Or.inl ⟨17,2,by decide,rfl⟩
  · exact Or.inl ⟨18,1,by decide,rfl⟩
  · exact Or.inr ⟨0,5,6,8,by decide,by decide,by decide,by decide,rfl⟩

private theorem plan20 {q : Nat} (hq : q < 24) : Plan (q+24) 20 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,19,by decide,rfl⟩
  · exact Or.inl ⟨2,18,by decide,rfl⟩
  · exact Or.inl ⟨3,17,by decide,rfl⟩
  · exact Or.inl ⟨4,16,by decide,rfl⟩
  · exact Or.inl ⟨5,15,by decide,rfl⟩
  · exact Or.inl ⟨0,20,by decide,rfl⟩
  · exact Or.inl ⟨1,19,by decide,rfl⟩
  · exact Or.inl ⟨2,18,by decide,rfl⟩
  · exact Or.inl ⟨3,17,by decide,rfl⟩
  · exact Or.inl ⟨4,16,by decide,rfl⟩
  · exact Or.inl ⟨5,15,by decide,rfl⟩
  · exact Or.inl ⟨0,20,by decide,rfl⟩
  · exact Or.inl ⟨1,19,by decide,rfl⟩
  · exact Or.inl ⟨2,18,by decide,rfl⟩
  · exact Or.inl ⟨3,17,by decide,rfl⟩
  · exact Or.inl ⟨4,16,by decide,rfl⟩
  · exact Or.inl ⟨5,15,by decide,rfl⟩
  · exact Or.inl ⟨0,20,by decide,rfl⟩
  · exact Or.inl ⟨1,19,by decide,rfl⟩
  · exact Or.inl ⟨2,18,by decide,rfl⟩
  · exact Or.inl ⟨3,17,by decide,rfl⟩
  · exact Or.inl ⟨4,16,by decide,rfl⟩
  · exact Or.inl ⟨5,15,by decide,rfl⟩
  · exact Or.inl ⟨0,20,by decide,rfl⟩

private theorem plan21 {q : Nat} (hq : q < 24) : Plan (q+24) 21 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,20,by decide,rfl⟩
  · exact Or.inl ⟨2,19,by decide,rfl⟩
  · exact Or.inl ⟨6,15,by decide,rfl⟩
  · exact Or.inl ⟨20,1,by decide,rfl⟩
  · exact Or.inl ⟨0,21,by decide,rfl⟩
  · exact Or.inl ⟨1,20,by decide,rfl⟩
  · exact Or.inl ⟨2,19,by decide,rfl⟩
  · exact Or.inl ⟨0,21,by decide,rfl⟩
  · exact Or.inl ⟨1,20,by decide,rfl⟩
  · exact Or.inl ⟨2,19,by decide,rfl⟩
  · exact Or.inl ⟨6,15,by decide,rfl⟩
  · exact Or.inl ⟨4,17,by decide,rfl⟩
  · exact Or.inl ⟨5,16,by decide,rfl⟩
  · exact Or.inl ⟨6,15,by decide,rfl⟩
  · exact Or.inl ⟨18,3,by decide,rfl⟩
  · exact Or.inl ⟨19,2,by decide,rfl⟩
  · exact Or.inl ⟨20,1,by decide,rfl⟩
  · exact Or.inl ⟨18,3,by decide,rfl⟩
  · exact Or.inl ⟨19,2,by decide,rfl⟩
  · exact Or.inl ⟨20,1,by decide,rfl⟩
  · exact Or.inl ⟨0,21,by decide,rfl⟩
  · exact Or.inl ⟨1,20,by decide,rfl⟩
  · exact Or.inl ⟨2,19,by decide,rfl⟩
  · exact Or.inl ⟨0,21,by decide,rfl⟩

private theorem plan22 {q : Nat} (hq : q < 24) : Plan (q+24) 22 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨5,17,by decide,rfl⟩
  · exact Or.inl ⟨0,22,by decide,rfl⟩
  · exact Or.inl ⟨1,21,by decide,rfl⟩
  · exact Or.inl ⟨2,20,by decide,rfl⟩
  · exact Or.inl ⟨3,19,by decide,rfl⟩
  · exact Or.inl ⟨4,18,by decide,rfl⟩
  · exact Or.inl ⟨5,17,by decide,rfl⟩
  · exact Or.inl ⟨0,22,by decide,rfl⟩
  · exact Or.inl ⟨1,21,by decide,rfl⟩
  · exact Or.inl ⟨2,20,by decide,rfl⟩
  · exact Or.inl ⟨3,19,by decide,rfl⟩
  · exact Or.inl ⟨4,18,by decide,rfl⟩
  · exact Or.inl ⟨5,17,by decide,rfl⟩
  · exact Or.inl ⟨0,22,by decide,rfl⟩
  · exact Or.inl ⟨1,21,by decide,rfl⟩
  · exact Or.inl ⟨2,20,by decide,rfl⟩
  · exact Or.inl ⟨3,19,by decide,rfl⟩
  · exact Or.inl ⟨4,18,by decide,rfl⟩
  · exact Or.inl ⟨5,17,by decide,rfl⟩
  · exact Or.inl ⟨0,22,by decide,rfl⟩
  · exact Or.inl ⟨1,21,by decide,rfl⟩
  · exact Or.inl ⟨2,20,by decide,rfl⟩
  · exact Or.inl ⟨3,19,by decide,rfl⟩
  · exact Or.inl ⟨4,18,by decide,rfl⟩

private theorem plan23 {q : Nat} (hq : q < 24) : Plan (q+24) 23 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨4,19,by decide,rfl⟩
  · exact Or.inl ⟨5,18,by decide,rfl⟩
  · exact Or.inl ⟨6,17,by decide,rfl⟩
  · exact Or.inl ⟨7,16,by decide,rfl⟩
  · exact Or.inl ⟨8,15,by decide,rfl⟩
  · exact Or.inl ⟨0,23,by decide,rfl⟩
  · exact Or.inl ⟨1,22,by decide,rfl⟩
  · exact Or.inl ⟨2,21,by decide,rfl⟩
  · exact Or.inl ⟨3,20,by decide,rfl⟩
  · exact Or.inl ⟨4,19,by decide,rfl⟩
  · exact Or.inl ⟨5,18,by decide,rfl⟩
  · exact Or.inl ⟨6,17,by decide,rfl⟩
  · exact Or.inl ⟨7,16,by decide,rfl⟩
  · exact Or.inl ⟨8,15,by decide,rfl⟩
  · exact Or.inl ⟨9,14,by decide,rfl⟩
  · exact Or.inl ⟨19,4,by decide,rfl⟩
  · exact Or.inl ⟨20,3,by decide,rfl⟩
  · exact Or.inl ⟨21,2,by decide,rfl⟩
  · exact Or.inl ⟨22,1,by decide,rfl⟩
  · exact Or.inl ⟨14,9,by decide,rfl⟩
  · exact Or.inl ⟨0,23,by decide,rfl⟩
  · exact Or.inl ⟨1,22,by decide,rfl⟩
  · exact Or.inl ⟨2,21,by decide,rfl⟩
  · exact Or.inl ⟨3,20,by decide,rfl⟩

private theorem plan24 {q : Nat} (hq : q < 24) : Plan (q+24) 24 := by
  rcases residue_cases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨4,20,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨5,19,by decide,rfl⟩
  · exact Or.inl ⟨5,19,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨4,20,by decide,rfl⟩
  · exact Or.inl ⟨5,19,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩
  · exact Or.inl ⟨1,23,by decide,rfl⟩
  · exact Or.inl ⟨5,19,by decide,rfl⟩
  · exact Or.inl ⟨0,24,by decide,rfl⟩

private theorem small_plan {q d : Nat} (hq : q < 24) (lo : 12 ≤ d) (hi : d ≤ 24) :
    Plan (q+24) d := by
  have hd : d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plan12 hq
  · exact plan13 hq
  · exact plan14 hq
  · exact plan15 hq
  · exact plan16 hq
  · exact plan17 hq
  · exact plan18 hq
  · exact plan19 hq
  · exact plan20 hq
  · exact plan21 hq
  · exact plan22 hq
  · exact plan23 hq
  · exact plan24 hq

theorem middle_profiles {ms : List Nat} {a : Nat → Nat} {b : Nat}
    (hn : ms.Nodup) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ht : Boundary ms a b) : Middle ms a := by
  intro d lo hi
  apply use_plan hn h hs hb ht
  have hq : b % 24 < 24 := by omega
  rcases small_plan hq lo hi with ⟨i,j,hij,he⟩ | ⟨i,j,k,l,hij,hkl,hi',hj',he⟩
  · exact Or.inl ⟨i,j,lift_bridge hb hij,he⟩
  · exact Or.inr ⟨i,j,k,l,lift_bridge hb hij,lift_bridge hb hkl,hi',hj',he⟩


/- The cutoff b still separates selected and omitted weights after one
   boundary slot is removed, even if no selected slot now weighs b. -/
def AtBoundary (ms : List Nat) (a : Nat → Nat) (b : Nat) : Prop :=
  ∃ m ∈ ms, ∃ j, a m = j + 1 ∧ weight m j = b

theorem drop_boundary {ms : List Nat} {a : Nat → Nat} {b : Nat}
    (hn : ms.Nodup) (h : Cut ms a b) (ha : AtBoundary ms a b) :
    ∃ p, tally ms p + 1 = tally ms a ∧ cost ms p + b = cost ms a ∧ Cut ms p b := by
  obtain ⟨m,hm,j,hj,hw⟩ := ha
  let p := put a m j
  refine ⟨p,?_,?_,?_⟩
  · have ht := tally_put hn hm a j (fun _ z => z)
    change tally ms p + a m = tally ms a + j at ht
    omega
  · have ht := tally_put hn hm a j rowCost
    change cost ms p + rowCost m (a m) = cost ms a + rowCost m j at ht
    have he : rowCost m (j+1) = rowCost m j + weight m j := rfl
    rw [hj, he, hw] at ht
    omega
  · intro n hn' k
    by_cases he : n = m
    · subst n
      rw [show p m = j by simp [p, put]]
      constructor
      · intro hk
        exact (h m hm k).1 (by omega)
      · intro hk
        by_cases he' : k = j
        · subst k
          exact Nat.le_of_eq hw.symm
        · exact (h m hm k).2 (by omega)
    · rw [show p n = a n by simp [p, put, he]]
      exact h n hn' k

private theorem many {ms : List Nat} {a : Nat → Nat} {b : Nat}
    (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b) :
    1 ∈ ms ∧ 4 ≤ tally ms a := by
  have hone := hs 1 (by decide) (by omega)
  have ht := tally_term hone a
  have he : weight 1 3 = 46 := rfl
  have hu := (h 1 hone 3).2
  exact ⟨hone,by omega⟩

theorem fallback {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hl : Labels ms) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ha : AtBoundary ms a b) (hd : d ≤ 11) :
    Attains (cost ms a + d) (tally ms a - 1) := by
  have hk := (many h hs hb).2
  obtain ⟨p,hc,he,hp⟩ := drop_boundary hl.1 h ha
  have hv := large_attains (d := b+d) hl hp hs (by omega) hb (by omega) (by omega)
  rw [show cost ms p + (b+d) = cost ms a + d by omega,
      show tally ms p = tally ms a - 1 by omega] at hv
  exact hv

private theorem next_bound {ms : List Nat} {a : Nat → Nat} {b next : Nat}
    (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b) (hn : Cut ms a next) :
    next ≤ b + 6 := by
  obtain ⟨v,hv,hv',hr⟩ := residue b 0
  have hm := hs v (by omega) (by omega)
  have he := empty_row h hm hv
  have ho := (hn v hm 0).2 (by omega)
  rw [wzero] at ho
  omega

theorem interval {ms : List Nat} {a : Nat → Nat} {b d : Nat}
    (hl : Labels ms) (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ht : Boundary ms a b) (lo : 12 ≤ d) (hi : d ≤ b+15) :
    Attains (cost ms a + d) (tally ms a) := by
  have hk := (many h hs hb).2
  by_cases hd : d ≤ 24
  · exact middle_attains hl h (by omega) hb (middle_profiles hl.1 h hs hb ht) lo hd
  · exact large_attains hl h hs (by omega) hb (by omega) hi

/- N is expressed as cost ms a + d. The second cut can be the first
   omitted weight. It need not be witnessed as long as it exceeds d. -/
theorem maximum_rule {ms : List Nat} {a : Nat → Nat} {b d next : Nat}
    (hl : Labels ms) (hr : Encoded ms (cost ms a + d))
    (h : Cut ms a b) (hs : Supply ms b) (hb : 121 ≤ b)
    (ht : Boundary ms a b) (ha : AtBoundary ms a b)
    (hn : Cut ms a next) (hd : d < next) :
    (Maximum (cost ms a + d) (tally ms a) ↔ 12 ≤ d ∨ Test ms a b d) ∧
    (Maximum (cost ms a + d) (tally ms a - 1) ↔ d ≤ 11 ∧ ¬ Test ms a b d) := by
  obtain ⟨hone,hk⟩ := many h hs hb
  have hu : ∀ j, Attains (cost ms a + d) j → j ≤ tally ms a :=
    fun _ hj => budget_upper hr hn (by omega) hj
  have hn' := next_bound h hs hb hn
  have exactK : Attains (cost ms a + d) (tally ms a) ↔ 12 ≤ d ∨ Test ms a b d := by
    by_cases hsmall : d ≤ 11
    · have he := small_iff hl hone hr h (by omega) hb hsmall
      exact ⟨fun hx => Or.inr (he.mp hx),
        fun hx => he.mpr (hx.resolve_left (by omega))⟩
    · exact ⟨fun _ => Or.inl (by omega), fun _ => interval hl h hs hb ht (by omega) (by omega)⟩
  constructor
  · exact ⟨fun hm => exactK.mp hm.1, fun hpass => ⟨exactK.mpr hpass,hu⟩⟩
  · constructor
    · intro hm
      have hfail : ¬ (12 ≤ d ∨ Test ms a b d) := by
        intro hpass
        have := hm.2 _ (exactK.mpr hpass)
        omega
      have hsmall : ¬ 12 ≤ d := fun h12 => hfail (Or.inl h12)
      exact ⟨by omega, fun hp => hfail (Or.inr hp)⟩
    · rintro ⟨hsmall,hfail⟩
      refine ⟨fallback hl h hs hb ha hsmall, ?_⟩
      intro j hj
      have hj' := hu j hj
      by_cases he : j = tally ms a
      · subst j
        exact False.elim (hfail ((exactK.mp hj).resolve_left (by omega)))
      · omega

end PrimitiveHeight
