import Init

set_option autoImplicit false
set_option warningAsError true

namespace TransLag

/- The black labels are the first block of the array, in depth order.
   The even and odd formulas below avoid dividing a product or subtracting
   from one. The table is recovered in array_table. -/

def u (m : Nat) : Nat := m / 2
def v (m : Nat) : Nat := m - u m
def trunk (m : Nat) : Nat := m + u m
def q (m : Nat) : Nat := if m = 2 * u m then m + 2 else m
def black (m : Nat) : Nat :=
  if m = 2 * u m then q m * (u m + 1) else q m * u m + 1
def white (m : Nat) : Nat :=
  if m = 2 * u m then q m * (u m + 1) else q m * u m + 2 * u m

private theorem halves (m : Nat) (hm : 2 ≤ m) :
    1 ≤ u m ∧ u m ≤ v m ∧ u m + v m = m ∧
      (m = 2 * u m ∨ m = 2 * u m + 1) := by
  unfold v u
  omega

theorem parameters (m : Nat) (hm : 2 ≤ m) :
    q m ≤ black m ∧ black m ≤ white m ∧ q m * u m < white m ∧
    black m + white m = q m * q m ∧
    q m * u m + black m * v m = q m * v m + white m * u m := by
  obtain ⟨hu, _, huv, parity⟩ := halves m hm
  have hqu : q m ≤ q m * u m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q m) hu
  by_cases he : m = 2 * u m
  · have hq : q m = m + 2 := by simp only [q, ite_eq_left he]
    have hv : v m = u m := by omega
    have hsq : q m * q m = q m * (u m + 1) + q m * (u m + 1) := by
      rw [← Nat.mul_add]
      exact congrArg (fun a => q m * a) (show q m = u m + 1 + (u m + 1) by omega)
    have hb : black m = q m * (u m + 1) := by rw [black, ite_eq_left he]
    have hw : white m = q m * (u m + 1) := by rw [white, ite_eq_left he]
    rw [hb, hw, hv]
    refine ⟨?_, Nat.le_refl _, ?_, hsq.symm, rfl⟩
    · rw [Nat.mul_succ]
      omega
    · rw [Nat.mul_succ]
      omega
  · have ho : m = 2 * u m + 1 := by omega
    have hq : q m = m := by simp only [q, ite_eq_right he]
    have hv : v m = u m + 1 := by omega
    have hsq : q m * q m = q m * u m + q m * u m + q m := by
      rw [← Nat.mul_add, ← Nat.mul_succ]
      exact congrArg (fun a => q m * a) (show q m = u m + u m + 1 by omega)
    have hprod : q m * u m = 2 * (u m * u m) + u m := by
      calc
        q m * u m = (2 * u m + 1) * u m :=
          congrArg (fun a => a * u m) (by omega)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    simp only [black, white, ite_eq_right he, hv, Nat.mul_add, Nat.mul_one, Nat.add_mul,
      Nat.one_mul, Nat.mul_assoc]
    omega

theorem array_table (m : Nat) (hm : 2 ≤ m) :
    (m = 2 * u m ∧ q m = 2 * u m + 2 ∧
      black m = q m * q m / 2 ∧ white m = q m * q m / 2) ∨
    (m = 2 * u m + 1 ∧ q m = m ∧
      black m = q m * u m + 1 ∧ white m = q m * v m - 1) := by
  obtain ⟨_, _, huv, parity⟩ := halves m hm
  have hsq := (parameters m hm).2.2.2.1
  by_cases he : m = 2 * u m
  · left
    have hq : q m = m + 2 := by simp only [q, ite_eq_left he]
    have heq : black m = white m := by simp only [black, white, ite_eq_left he]
    omega
  · right
    have hq : q m = m := by simp only [q, ite_eq_right he]
    have hv : v m = u m + 1 := by omega
    refine ⟨by omega, hq, ?_, ?_⟩
    · rw [black, ite_eq_right he]
    · rw [white, ite_eq_right he, hv, Nat.mul_succ]
      omega

def depth (m k : Nat) : Nat := 4 * m * (k + 1)

theorem depth_spacing (m i j : Nat) (h : i < j) :
    depth m i + 4 * m ≤ depth m j := by
  unfold depth
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem depth_min (m i : Nat) : 4 * m ≤ depth m i := by
  unfold depth
  rw [Nat.mul_succ]
  omega

/- Sums over the two blocks. Functions on a depth specify the private
   contribution at one label, after taking any required union. -/

def total (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total F k + F k

def mass (m : Nat) (F G : Nat → Nat) : Nat :=
  1 + trunk m + total (fun i => F (depth m i)) (black m) +
    total (fun i => G (depth m (black m + i))) (white m)

def base (m : Nat) : Nat := mass m (fun d => d) (fun d => d)

def sizeX (m : Nat) : Nat :=
  mass m (fun d => d + v m) (fun d => d) + q m * u m

def sizeY (m : Nat) : Nat :=
  mass m (fun d => d) (fun d => d + u m) + q m * v m

private theorem total_shift (F G : Nat → Nat) (a b k : Nat)
    (h : ∀ i, F i + a = G i + b) :
    total F k + k * a = total G k + k * b := by
  induction k with
  | zero => simp only [total, Nat.zero_mul]
  | succ k ih =>
    simp only [total, Nat.succ_mul]
    have hstep := h k
    omega

private theorem mass_shift (m : Nat) (F G : Nat → Nat) (a b c d : Nat)
    (hf : ∀ x, 4 * m ≤ x → F x + a = x + b)
    (hg : ∀ x, 4 * m ≤ x → G x + c = x + d) :
    mass m F G + black m * a + white m * c =
      base m + black m * b + white m * d := by
  have hb := total_shift (fun i => F (depth m i)) (fun i => depth m i) a b (black m)
    (fun i => hf _ (depth_min m i))
  have hw := total_shift (fun i => G (depth m (black m + i)))
    (fun i => depth m (black m + i)) c d (white m)
    (fun i => hg _ (depth_min m (black m + i)))
  change 1 + trunk m + total (fun i => F (depth m i)) (black m) +
      total (fun i => G (depth m (black m + i))) (white m) +
      black m * a + white m * c =
    1 + trunk m + total (fun i => depth m i) (black m) +
      total (fun i => depth m (black m + i)) (white m) +
      black m * b + white m * d
  omega

theorem endpoint_sizes (m : Nat) (hm : 2 ≤ m) :
    sizeX m = base m + black m * v m + q m * u m ∧
    sizeY m = base m + white m * u m + q m * v m ∧
    sizeX m = sizeY m := by
  have hx := mass_shift m (fun d => d + v m) (fun d => d) 0 (v m) 0 0
    (by intros; rfl) (by intros; rfl)
  have hy := mass_shift m (fun d => d) (fun d => d + u m) 0 0 0 (u m)
    (by intros; rfl) (by intros; rfl)
  simp only [Nat.mul_zero, Nat.add_zero] at hx hy
  have he := (parameters m hm).2.2.2.2
  unfold sizeX sizeY
  omega

/- The two expressions use z = u - i and x = i - u, respectively.
   All subtractions are truncated on Nat, including the drop below the
   end of a private path. -/

def leftStage (m t z : Nat) : Nat :=
  mass m (fun d => max (d + v m) (d - t - z))
    (fun d => max d (d + u m - t - z)) + q m * z

def rightStage (m t x : Nat) : Nat :=
  mass m (fun d => max (d + v m - x) (d - t))
    (fun d => max (d - x) (d + u m - t)) +
    q m * x + (q m * q m - q m) * (x - v m)

def pivot (m t : Nat) : Nat :=
  base m + black m * v m + white m * (u m - t)

def extra (m t : Nat) : Nat := white m * (u m - t) - q m * u m

theorem left_formula (m t z : Nat) (ht : t ≤ u m) :
    leftStage m t z =
      base m + black m * v m + white m * (u m - t - z) + q m * z := by
  have he := mass_shift m (fun d => max (d + v m) (d - t - z))
    (fun d => max d (d + u m - t - z)) 0 (v m) 0 (u m - t - z)
    (by
      intro d _
      exact Nat.max_eq_left (show d - t - z ≤ d + v m by omega))
    (by
      intro d _
      by_cases hz : z ≤ u m - t
      · rw [Nat.max_eq_right (show d ≤ d + u m - t - z by omega)]
        omega
      · rw [Nat.max_eq_left (show d + u m - t - z ≤ d by omega)]
        omega)
  simp only [Nat.mul_zero, Nat.add_zero] at he
  unfold leftStage
  rw [he]

theorem right_formula (m t x : Nat) (ht : t ≤ u m) (hx : x ≤ v m + t) :
    rightStage m t x + black m * x =
      pivot m t + q m * x + (q m * q m - q m) * (x - v m) := by
  have hu : u m ≤ m := by unfold u; omega
  have he := mass_shift m (fun d => max (d + v m - x) (d - t))
    (fun d => max (d - x) (d + u m - t)) x (v m) 0 (u m - t)
    (by
      intro d hd
      rw [Nat.max_eq_left (show d - t ≤ d + v m - x by omega)]
      omega)
    (by
      intro d _
      rw [Nat.max_eq_right (show d - x ≤ d + u m - t by omega)]
      omega)
  simp only [Nat.mul_zero, Nat.add_zero] at he
  unfold rightStage pivot
  omega

/- Beyond the column stems, a further step gains exactly W points.
   Measure this segment backwards from the Y endpoint. -/
theorem last_segment (m t x : Nat) (hm : 2 ≤ m) (ht : t ≤ u m)
    (hlo : v m ≤ x) (hhi : x ≤ v m + t) :
    rightStage m t x + white m * (v m + t - x) = sizeX m := by
  obtain ⟨hqb, _, _, hsq, _⟩ := parameters m hm
  obtain ⟨_, hy, he⟩ := endpoint_sizes m hm
  have hr := right_formula m t x ht hhi
  unfold pivot at hr
  have hq : q m * x = q m * v m + q m * (x - v m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
  have hb : black m * x = black m * v m + black m * (x - v m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
  have hrow : (q m * q m - q m) * (x - v m) + q m * (x - v m) =
      black m * (x - v m) + white m * (x - v m) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact congrArg (fun k => k * (x - v m)) (by omega)
  have hw : white m * (u m - t) + white m * (x - v m) +
      white m * (v m + t - x) = white m * u m := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact congrArg (fun k => white m * k) (by omega)
  omega

theorem stage_endpoints (m t : Nat) (hm : 2 ≤ m) (ht : t ≤ u m) :
    leftStage m t (u m) = sizeX m ∧ rightStage m t (v m + t) = sizeX m ∧
    leftStage m t 0 = pivot m t ∧ rightStage m t 0 = pivot m t := by
  have hl := left_formula m t (u m) ht
  have hr := last_segment m t (v m + t) hm ht (by omega) (by omega)
  have hl0 := left_formula m t 0 ht
  have hr0 := right_formula m t 0 ht (by omega)
  have hx := (endpoint_sizes m hm).1
  have hz : u m - t - u m = 0 := by omega
  simp only [hz, Nat.sub_self, Nat.zero_sub, Nat.sub_zero, Nat.mul_zero,
    Nat.add_zero] at hl hr hl0 hr0
  unfold pivot at hr0 ⊢
  omega

theorem peak (m t : Nat) (hm : 2 ≤ m) :
    max (sizeX m) (pivot m t) = sizeX m + extra m t := by
  have hx := (endpoint_sizes m hm).1
  unfold extra pivot
  by_cases h : white m * (u m - t) ≤ q m * u m
  · rw [Nat.max_eq_left (show base m + black m * v m + white m * (u m - t) ≤ sizeX m by omega)]
    omega
  · rw [Nat.max_eq_right (show sizeX m ≤ base m + black m * v m + white m * (u m - t) by omega)]
    omega

theorem stage_bounds (m t : Nat) (hm : 2 ≤ m) (ht : t ≤ u m) :
    (∀ z, z ≤ u m → leftStage m t z ≤ sizeX m + extra m t) ∧
    (∀ x, x ≤ v m + t → rightStage m t x ≤ sizeX m + extra m t) := by
  obtain ⟨hqb, hbw, _, _, _⟩ := parameters m hm
  have hn := (endpoint_sizes m hm).1
  have hp : pivot m t ≤ sizeX m + extra m t := by
    rw [← peak m t hm]
    exact Nat.le_max_right _ _
  constructor
  · intro z hz
    rw [left_formula m t z ht]
    by_cases h : z ≤ u m - t
    · have hw : white m * z + white m * (u m - t - z) = white m * (u m - t) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le h]
      have hq := Nat.mul_le_mul_right z (Nat.le_trans hqb hbw)
      unfold pivot at hp
      omega
    · have hzero : u m - t - z = 0 := by omega
      rw [hzero, Nat.mul_zero]
      have hq := Nat.mul_le_mul_left (q m) hz
      omega
  · intro x hx
    by_cases h : v m ≤ x
    · have hlast := last_segment m t x hm ht h hx
      omega
    · have hr := right_formula m t x ht hx
      have hzero : x - v m = 0 := by omega
      rw [hzero, Nat.mul_zero] at hr
      have hq := Nat.mul_le_mul_right x hqb
      omega

def Fits (m t f : Nat) : Prop :=
  (∀ z, z ≤ u m → leftStage m t z ≤ sizeX m + f) ∧
  (∀ x, x ≤ v m + t → rightStage m t x ≤ sizeX m + f)

theorem fits_iff (m t f : Nat) (hm : 2 ≤ m) (ht : t ≤ u m) :
    Fits m t f ↔ extra m t ≤ f := by
  constructor
  · intro h
    have hp := h.1 0 (Nat.zero_le _)
    rw [(stage_endpoints m t hm ht).2.2.1] at hp
    have hn := (endpoint_sizes m hm).1
    unfold pivot at hp
    unfold extra
    omega
  · intro hf
    obtain ⟨hl, hr⟩ := stage_bounds m t hm ht
    constructor
    · intro z hz
      have hbound := hl z hz
      omega
    · intro x hx
      have hbound := hr x hx
      omega

/- A split of the extra length between the two directions has a
   compulsory contribution at the stage with equal coordinate depths. -/

def critical (m r s : Nat) : Nat :=
  mass m (fun d => d + v m - r) (fun d => d + u m - s)

theorem critical_balance (m r s : Nat) (hrs : r + s ≤ u m) :
    critical m r s + black m * r + white m * s =
      base m + black m * v m + white m * u m := by
  have hu : u m ≤ m := by unfold u; omega
  exact mass_shift m (fun d => d + v m - r) (fun d => d + u m - s)
    r (v m) s (u m) (by intro d hd; omega) (by intro d hd; omega)

theorem best_split (m r s : Nat) (hm : 2 ≤ m) (hrs : r + s ≤ u m) :
    critical m 0 (r + s) = pivot m (r + s) ∧
    pivot m (r + s) ≤ critical m r s := by
  have hbw := (parameters m hm).2.1
  have hsplit := critical_balance m r s hrs
  have hzero := critical_balance m 0 (r + s) (by omega)
  rw [Nat.mul_zero] at hzero
  have hw : white m * (r + s) + white m * (u m - (r + s)) = white m * u m := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hrs]
  have hcmp := Nat.mul_le_mul_right r hbw
  have hadd := Nat.mul_add (white m) r s
  unfold pivot
  omega

/- Invert the capacity inequality for any leaf allowance, even above
   the largest one needed for this array. -/
def delay (m f : Nat) : Nat := u m - (q m * u m + f) / white m

theorem delay_iff (m f t : Nat) (hm : 2 ≤ m) :
    delay m f ≤ t ↔ extra m t ≤ f := by
  have hw := (parameters m hm).2.2.1
  have hwpos : 0 < white m := by omega
  have hdiv : u m - t ≤ (q m * u m + f) / white m ↔
      white m * (u m - t) ≤ q m * u m + f := by
    rw [Nat.le_div_iff_mul_le hwpos, Nat.mul_comm (u m - t)]
  have flip (a b c : Nat) : a - b ≤ c ↔ a - c ≤ b := by omega
  have sub (a b c : Nat) : a ≤ b + c ↔ a - b ≤ c := by omega
  exact (flip (u m) ((q m * u m + f) / white m) t).trans
    (hdiv.trans (sub (white m * (u m - t)) (q m * u m) f))

theorem exact_delay (m f : Nat) (hm : 2 ≤ m) :
    delay m f ≤ u m ∧ Fits m (delay m f) f ∧
    ∀ r s, r + s < delay m f → sizeX m + f < critical m r s := by
  have hle : delay m f ≤ u m := Nat.sub_le (u m) ((q m * u m + f) / white m)
  refine ⟨hle, (fits_iff m _ f hm hle).2 ((delay_iff m f _ hm).1 (Nat.le_refl _)), ?_⟩
  intro r s hrs
  have hcrit := (best_split m r s hm (by omega)).2
  have hn := (endpoint_sizes m hm).1
  have hmiss : ¬ extra m (r + s) ≤ f := by
    intro h
    have he := (delay_iff m f (r + s) hm).2 h
    omega
  unfold extra at hmiss
  unfold pivot at hcrit
  omega

theorem invert_extra (m t : Nat) (hm : 2 ≤ m) (ht : t ≤ u m) :
    delay m (extra m t) = t := by
  have hle := (delay_iff m (extra m t) t hm).2 (Nat.le_refl _)
  have hw := (parameters m hm).2.2.1
  by_cases h : delay m (extra m t) < t
  · let k := delay m (extra m t)
    have hk : k < t := h
    have hfit : extra m k ≤ extra m t :=
      (delay_iff m (extra m t) k hm).1 (Nat.le_refl _)
    have hgap := Nat.mul_le_mul_left (white m)
      (show u m - t + 1 ≤ u m - k by omega)
    rw [Nat.mul_succ] at hgap
    unfold extra at hfit
    omega
  · omega

theorem sharp_endpoints (m : Nat) (hm : 2 ≤ m) :
    delay m 0 = u m ∧ delay m (u m * (white m - q m)) = 0 := by
  have hzero := invert_extra m (u m) hm (Nat.le_refl _)
  have hfull := invert_extra m 0 hm (Nat.zero_le _)
  have htop : extra m 0 = u m * (white m - q m) := by
    unfold extra
    obtain ⟨hqb, hbw, _⟩ := parameters m hm
    have hprod : u m * q m + u m * (white m - q m) = u m * white m := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_trans hqb hbw)]
    rw [Nat.sub_zero, Nat.mul_comm (white m) (u m), Nat.mul_comm (q m) (u m)]
    omega
  have hbot : extra m (u m) = 0 := by
    unfold extra
    rw [Nat.sub_self, Nat.mul_zero, Nat.zero_sub]
  rw [htop] at hfull
  rw [hbot] at hzero
  exact ⟨hzero, hfull⟩

def threshold (m : Nat) : Nat := sizeX m + u m * (white m - q m)

/- A labelled root-to-leaf path is addressed by a cell index and a
   depth. For two different labels, equality holds through the trunk,
   and through the stem precisely when the branch indices agree. -/

def row (m i : Nat) : Nat := i / q m
def column (m i : Nat) : Nat := i % q m

def heightX (m i : Nat) : Nat :=
  trunk m + depth m i + (if i < black m then m else u m)

def heightY (m i : Nat) : Nat :=
  trunk m + depth m i + (if i < black m then v m else m)

def same (m a : Nat) (S : Nat → Nat) (i j d e : Nat) : Prop :=
  d = e ∧ (i = j ∨ d ≤ trunk m ∨ (d ≤ trunk m + a ∧ S i = S j))

/- A route sends each labelled path to a target path by a truncated
   depth shift. It respects shared ancestors and returns each leaf
   to its ancestor l levels up after the opposite route. No bijection,
   constant loss, or lower bound on either loss is assumed. -/

def Route (m l a b : Nat) (P Q S T F G A B : Nat → Nat) : Prop :=
  (∀ i, i < q m * q m →
    F i < q m * q m ∧ P i - A i ≤ Q (F i) ∧
    same m a S (G (F i)) i (P i - A i - B (F i)) (P i - l)) ∧
  (∀ i j d, i < q m * q m → j < q m * q m → d ≤ P i → d ≤ P j →
    same m a S i j d d →
    same m b T (F i) (F j) (d - A i) (d - A j))

def Routes (m l : Nat) (F G A B : Nat → Nat) : Prop :=
  Route m l (u m) (v m) (heightX m) (heightY m) (row m) (column m) F G A B ∧
  Route m l (v m) (u m) (heightY m) (heightX m) (column m) (row m) G F B A

private theorem shift_route (m l a b x y : Nat) (P Q S T : Nat → Nat)
    (hxy : x + y = l) (ha : a ≤ x) (hp : ∀ i, P i - x ≤ Q i) :
    Route m l a b P Q S T (fun i => i) (fun i => i) (fun _ => x) (fun _ => y) := by
  constructor
  · intro i hi
    have he : P i - x - y = P i - l := by omega
    exact ⟨hi, hp i, he, Or.inl rfl⟩
  · intro i j d _ _ _ _ h
    change same m b T i j (d - x) (d - x)
    refine ⟨rfl, ?_⟩
    rcases h.2 with hij | hd | ⟨hd, _⟩
    · exact Or.inl hij
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))

theorem witness_routes (m t : Nat) (hm : 2 ≤ m) :
    Routes m (m + t) (fun i => i) (fun i => i) (fun _ => u m) (fun _ => v m + t) := by
  have huv := (halves m hm).2.2.1
  constructor
  · apply shift_route
    · omega
    · omega
    · intro i
      unfold heightX heightY
      by_cases h : i < black m
      · rw [ite_eq_left h, ite_eq_left h]
        omega
      · rw [ite_eq_right h, ite_eq_right h]
        omega
  · apply shift_route
    · omega
    · omega
    · intro i
      unfold heightX heightY
      by_cases h : i < black m
      · rw [ite_eq_left h, ite_eq_left h]
        omega
      · rw [ite_eq_right h, ite_eq_right h]
        omega

/- Descend from the largest index. If a label strictly increased,
   its image would already be fixed and would have two preimages. -/
private theorem fixed_indices (n : Nat) (F G : Nat → Nat)
    (h : ∀ i, i < n → F i < n ∧ G (F i) = i ∧ i ≤ F i) :
    ∀ i, i < n → F i = i := by
  have aux : ∀ k i, i < n → n - i ≤ k → F i = i := by
    intro k
    induction k with
    | zero => intro i hi hk; omega
    | succ k ih =>
      intro i hi hk
      obtain ⟨hfi, hgi, hle⟩ := h i hi
      by_cases he : i = F i
      · exact he.symm
      · have he' := ih (F i) hfi (by omega)
        have hgf := (h (F i) hfi).2.1
        rw [he'] at hgf
        exact hgf.symm.trans hgi
  intro i hi
  exact aux n i hi (by omega)

private theorem route_rigidity (m l a b j : Nat) (P Q S T F G A B : Nat → Nat)
    (hl : l < trunk m) (ha : a ≤ m)
    (hp : ∀ i, trunk m + depth m i ≤ P i)
    (hq : ∀ i, Q i ≤ trunk m + depth m i + m)
    (hj : j < q m * q m) (hs : S 0 = S j) (ht : T 0 ≠ T j)
    (hr : Route m l a b P Q S T F G A B) :
    a ≤ A 0 ∧ ∀ i, i < q m * q m → F i = i ∧ A i = A 0 ∧ A i + B i = l := by
  have hc : trunk m ≤ 2 * m := by unfold trunk u; omega
  have hdeep : ∀ i, trunk m + a < P i - l := by
    intro i
    have hmin := depth_min m i
    have hpi := hp i
    omega
  have hmove : ∀ i, i < q m * q m →
      F i < q m * q m ∧ G (F i) = i ∧ i ≤ F i ∧ A i + B (F i) = l := by
    intro i hi
    obtain ⟨hfi, hcap, he, branch⟩ := hr.1 i hi
    have hd := hdeep i
    have hqi := hq (F i)
    have hpi := hp i
    have hback : G (F i) = i := by
      rcases branch with h | h | ⟨h, _⟩
      · exact h
      · omega
      · omega
    refine ⟨hfi, hback, ?_, by omega⟩
    by_cases h : F i < i
    · have hgap := depth_spacing m (F i) i h
      omega
    · omega
  have hfix := fixed_indices (q m * q m) F G (by
    intro i hi
    obtain ⟨hf, hg, hi', _⟩ := hmove i hi
    exact ⟨hf, hg, hi'⟩)
  have h0 : 0 < q m * q m := by omega
  have hsum : ∀ i, i < q m * q m → A i + B i = l := by
    intro i hi
    have h := (hmove i hi).2.2.2
    rw [hfix i hi] at h
    exact h
  have hstem : ∀ i, trunk m + a ≤ P i := by
    intro i
    have h := hdeep i
    omega
  constructor
  · have h := hr.2 0 j (trunk m + a) h0 hj (hstem 0) (hstem j)
      ⟨rfl, Or.inr (Or.inr ⟨Nat.le_refl _, hs⟩)⟩
    rw [hfix 0 h0, hfix j hj] at h
    rcases h.2 with he | hd | ⟨_, he⟩
    · exact False.elim (ht (congrArg T he))
    · omega
    · exact False.elim (ht he)
  · intro i hi
    have hi' := hstem i
    have h0' := hstem 0
    have h := hr.2 i 0 (trunk m) hi h0 (by omega) (by omega)
      ⟨rfl, Or.inr (Or.inl (Nat.le_refl _))⟩
    have he := h.1
    have hsumi := hsum i hi
    have hsum0 := hsum 0 h0
    exact ⟨hfix i hi, by omega, hsumi⟩

theorem rigid_routes (m l : Nat) (F G A B : Nat → Nat) (hm : 2 ≤ m)
    (hl : l < trunk m) (hr : Routes m l F G A B) :
    ∃ r s, l = m + r + s ∧ A 0 = u m + r ∧ B 0 = v m + s ∧
      ∀ i, i < q m * q m → F i = i ∧ G i = i ∧ A i = A 0 ∧ B i = B 0 := by
  obtain ⟨_, _, huv, _⟩ := halves m hm
  have hq : 2 ≤ q m := by
    unfold q
    split <;> omega
  have hqpos : 0 < q m := by omega
  have hqq : q m < q m * q m := by
    have h := Nat.mul_le_mul_left (q m) hq
    have he : q m * 2 = q m + q m := by
      calc
        q m * 2 = q m * 1 + q m := Nat.mul_succ _ 1
        _ = _ := by rw [Nat.mul_one]
    omega
  have hrow : row m 0 = row m 1 := by
    unfold row
    rw [Nat.div_eq_of_lt hqpos, Nat.div_eq_of_lt (show 1 < q m by omega)]
  have hcol : column m 0 ≠ column m 1 := by
    unfold column
    rw [Nat.mod_eq_of_lt hqpos, Nat.mod_eq_of_lt (show 1 < q m by omega)]
    omega
  have hcol' : column m 0 = column m (q m) := by
    unfold column
    rw [Nat.mod_eq_of_lt hqpos, Nat.mod_self]
  have hrow' : row m 0 ≠ row m (q m) := by
    unfold row
    rw [Nat.div_eq_of_lt hqpos, Nat.div_self hqpos]
    omega
  have hx := route_rigidity m l (u m) (v m) 1 (heightX m) (heightY m)
    (row m) (column m) F G A B hl (by omega)
    (by intro i; unfold heightX; omega)
    (by intro i; unfold heightY; split <;> omega)
    (by omega) hrow hcol hr.1
  have hy := route_rigidity m l (v m) (u m) (q m) (heightY m) (heightX m)
    (column m) (row m) G F B A hl (by omega)
    (by intro i; unfold heightY; omega)
    (by intro i; unfold heightX; split <;> omega)
    hqq hcol' hrow' hr.2
  have ha := hx.1
  have hb := hy.1
  have hsum := (hx.2 0 (by omega)).2.2
  refine ⟨A 0 - u m, B 0 - v m, by omega, by omega, by omega, ?_⟩
  intro i hi
  exact ⟨(hx.2 i hi).1, (hy.2 i hi).1, (hx.2 i hi).2.1, (hy.2 i hi).2.1⟩

theorem minimum_route_lag (m : Nat) (hm : 2 ≤ m) :
    Routes m m (fun i => i) (fun i => i) (fun _ => u m) (fun _ => v m) ∧
    ∀ l F G A B, Routes m l F G A B → m ≤ l := by
  constructor
  · exact witness_routes m 0 hm
  · intro l F G A B hr
    by_cases h : l < trunk m
    · obtain ⟨r, s, he, _⟩ := rigid_routes m l F G A B hm h hr
      omega
    · unfold trunk at h
      omega

theorem short_route_cost (m f h l : Nat) (F G A B : Nat → Nat) (hm : 2 ≤ m)
    (hl : l < m + delay m f) (hr : Routes m l F G A B) :
    sizeX m + f + h < critical m (A 0 - u m) (B 0 - v m) + h := by
  obtain ⟨hd, _, hshort⟩ := exact_delay m f hm
  have hc : l < trunk m := by unfold trunk; omega
  obtain ⟨r, s, he, ha, hb, _⟩ := rigid_routes m l F G A B hm hc hr
  have hcost := hshort r s (by omega)
  have hra : A 0 - u m = r := by omega
  have hsb : B 0 - v m = s := by omega
  rw [hra, hsb]
  omega

/- f extra root leaves supply capacity. h isolated fixed points count
   on both sides of each capacity comparison. There is no restriction
   on t in this definition and no reference to the inverse formula. -/
def Realizes (m N l f h : Nat) : Prop :=
  sizeX m + f + h = N ∧
  (∃ t, l = m + t ∧
    Routes m l (fun i => i) (fun i => i) (fun _ => u m) (fun _ => v m + t) ∧
    Fits m t f) ∧
  ∀ k F G A B, k < l → Routes m k F G A B →
    N < critical m (A 0 - u m) (B 0 - v m) + h

theorem realizes_iff (m N l f h : Nat) (hm : 2 ≤ m) :
    Realizes m N l f h ↔ sizeX m + f + h = N ∧ l = m + delay m f := by
  obtain ⟨hd, hfit, _⟩ := exact_delay m f hm
  constructor
  · rintro ⟨hn, ⟨t, he, _, hft⟩, hshort⟩
    have hlow : delay m f ≤ t := by
      by_cases ht : t ≤ u m
      · exact (delay_iff m f t hm).2 ((fits_iff m t f hm ht).1 hft)
      · omega
    refine ⟨hn, ?_⟩
    by_cases hlt : m + delay m f < l
    · have hcost := hshort (m + delay m f) (fun i => i) (fun i => i)
        (fun _ => u m) (fun _ => v m + delay m f) hlt (witness_routes m _ hm)
      have hzero : 0 + delay m f ≤ u m := by omega
      have hcrit := (best_split m 0 (delay m f) hm hzero).1
      have hp := hfit.1 0 (Nat.zero_le _)
      rw [(stage_endpoints m (delay m f) hm hd).2.2.1] at hp
      have hv : v m + delay m f - v m = delay m f := by omega
      change N < critical m (u m - u m) (v m + delay m f - v m) + h at hcost
      rw [Nat.sub_self, hv] at hcost
      rw [Nat.zero_add] at hcrit
      omega
    · omega
  · rintro ⟨hn, he⟩
    subst N
    subst l
    refine ⟨rfl, ⟨delay m f, rfl, witness_routes m _ hm, hfit⟩, ?_⟩
    intro k F G A B hk hr
    exact short_route_cost m f h k F G A B hm hk hr

theorem spectrum (m N l : Nat) (hm : 2 ≤ m) (hN : threshold m ≤ N) :
    (m ≤ l ∧ l ≤ m + m / 2) ↔ ∃ f h, Realizes m N l f h := by
  constructor
  · intro hl
    let t := l - m
    have ht : t ≤ u m := by unfold t u; omega
    have he := invert_extra m t hm ht
    have htop := (sharp_endpoints m hm).2
    have hf : extra m t ≤ u m * (white m - q m) :=
      (delay_iff m (u m * (white m - q m)) t hm).1 (by omega)
    unfold threshold at hN
    have hcap : sizeX m + extra m t ≤ N := by omega
    refine ⟨extra m t, N - (sizeX m + extra m t), (realizes_iff m _ _ _ _ hm).2 ?_⟩
    constructor
    · omega
    · rw [he]
      unfold t
      omega
  · rintro ⟨f, h, hr⟩
    have he := ((realizes_iff m N l f h hm).1 hr).2
    have hle := (exact_delay m f hm).1
    unfold u at hle
    omega

end TransLag
