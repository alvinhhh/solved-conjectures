import Init
import Lean.Elab.Tactic.Omega

namespace KeySubmission

/-- Purchased projects in a row, stopping at its first unaffordable project. -/
def funded (cap : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if c ≤ cap then c :: funded (cap - c) cs else []

def prefixCost (cap : Nat) (costs : List Nat) : Nat := (funded cap costs).sum

theorem prefix_cons (cap c : Nat) (cs : List Nat) :
    prefixCost cap (c :: cs) = if c ≤ cap then c + prefixCost (cap - c) cs else 0 := by
  unfold prefixCost
  rw [funded]
  split <;> simp

theorem prefix_le (cap : Nat) (cs : List Nat) : prefixCost cap cs ≤ cap := by
  induction cs generalizing cap with
  | nil => simp [prefixCost, funded]
  | cons c cs ih =>
    rw [prefix_cons]
    have := ih (cap - c)
    split <;> omega

theorem prefix_full (cap : Nat) (cs : List Nat) (h : cs.sum ≤ cap) :
    prefixCost cap cs = cs.sum := by
  induction cs generalizing cap with
  | nil => rfl
  | cons c cs ih =>
    rw [List.sum_cons] at h
    rw [prefix_cons, ite_eq_left (show c ≤ cap by omega), ih _ (by omega), List.sum_cons]

/-- A second budget that covers the purchases already made can be used
    by resuming at the first unpurchased project. -/
theorem prefix_resume (first cap : Nat) (cs : List Nat) (h : prefixCost first cs ≤ cap) :
    prefixCost cap cs = prefixCost first cs +
      prefixCost (cap - prefixCost first cs) (cs.drop (funded first cs).length) := by
  induction cs generalizing first cap with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ≤ first
    · have h1 : prefixCost first (c :: cs) = c + prefixCost (first - c) cs := by
        rw [prefix_cons, ite_eq_left hc]
      rw [h1] at h ⊢
      rw [funded, ite_eq_left hc, List.length_cons, List.drop_succ_cons,
        prefix_cons, ite_eq_left (show c ≤ cap by omega),
        ih (first - c) (cap - c) (by omega), Nat.sub_sub, Nat.add_assoc]
    · rw [prefix_cons first, ite_eq_right hc, funded, ite_eq_right hc]
      simp

/-- Strip any affordable initial block of plain copies. -/
theorem plain_block (m k C cap : Nat) (cs : List Nat)
    (hk : m ≤ k) (hc : m * C ≤ cap) :
    prefixCost cap (List.replicate k C ++ cs) =
      m * C + prefixCost (cap - m * C) (List.replicate (k - m) C ++ cs) := by
  induction m generalizing k cap with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_mul] at hc
      rw [List.replicate_succ, List.cons_append, prefix_cons,
        ite_eq_left (show C ≤ cap by omega), ih k (cap - C) (by omega) (by omega),
        Nat.succ_mul, Nat.succ_sub_succ_eq_sub,
        show cap - C - m * C = cap - (m * C + C) by omega]
      omega

/-- Restoring the base cost of each large project from its increment. -/
def priced (C : Nat) (ds : List Nat) := ds.map (fun d => C + d)

theorem priced_sum (C : Nat) (ds : List Nat) :
    (priced C ds).sum = ds.length * C + ds.sum := by
  induction ds with
  | nil => simp [priced]
  | cons d ds ih =>
    change ((C + d) :: priced C ds).sum = _
    rw [List.sum_cons, ih, List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

theorem priced_plain (k C : Nat) (ds : List Nat) :
    priced C (List.replicate k 0 ++ ds) = List.replicate k C ++ priced C ds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    exact congrArg (List.cons C) ih

theorem priced_funded (C cap : Nat) (ds : List Nat) :
    ∃ ps rs : List Nat, ds = ps ++ rs ∧ funded cap (priced C ds) = priced C ps := by
  induction ds generalizing cap with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons d ds ih =>
    change ∃ ps rs : List Nat, d :: ds = ps ++ rs ∧
      funded cap ((C + d) :: priced C ds) = priced C ps
    rw [funded]
    split
    · obtain ⟨ps, rs, hp, hf⟩ := ih (cap - (C + d))
      exact ⟨d :: ps, rs, congrArg (List.cons d) hp, congrArg (List.cons (C + d)) hf⟩
    · exact ⟨[], d :: ds, rfl, rfl⟩

theorem sublist_bounds {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.length ≤ ys.length ∧ xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons _ _ ih =>
    simp only [List.length_cons, List.sum_cons]
    omega
  | cons_cons _ _ ih =>
    simp only [List.length_cons, List.sum_cons]
    omega

theorem zeros_sum (k : Nat) : (List.replicate k (0 : Nat)).sum = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih]

/-- Numerical data supplied by the subset-sum construction. The list incs
    records the positive increments in row order, including the padding P. -/
structure Game where
  X : List Nat
  Y : List Nat
  incs : List Nat
  M : Nat
  S : Nat
  T : Nat
  P : Nat
  f : Nat
  balance : T + T = S + M + P + 1
  posP : 0 < P
  posS : 0 < S
  xBound : ∀ x ∈ X, x ≤ M
  yBound : ∀ y ∈ Y, y ≤ S
  maxY : S ∈ Y
  gap : ∀ x ∈ X, ∀ y ∈ Y, x + y ≠ T - 1
  distinct : ∃ x ∈ X, ∃ z ∈ X, x ≠ z
  incCount : incs.length = f
  incSum : incs.sum = M + P
  complement : ∀ x ∈ X, ∃ ds : List Nat, ds.Sublist incs ∧ x + ds.sum = M + P

def Game.C (g : Game) := 4 * (1 + g.S + g.T + g.M + g.P)
def Game.q (g : Game) := 2 * g.f + 1
def Game.D (g : Game) := (g.f + 1) * g.C + g.T - 1
def Game.B (g : Game) := g.D + g.f * g.C + g.T
def Game.target (g : Game) := g.q * g.C + g.M + g.P

structure Alice where
  x : Nat
  k : Nat
  extra : List Nat

structure Bob where
  y : Nat
  key : Bool

abbrev Priority := Alice → Bob → Bool

def LegalA (g : Game) (a : Alice) : Prop :=
  a.x ∈ g.X ∧ a.k ≤ g.q ∧ a.extra.Sublist g.incs ∧ 0 < a.x + a.k + a.extra.length

def LegalB (g : Game) (b : Bob) : Prop :=
  b.y ∈ g.Y ∧ (0 < b.y ∨ b.key = true)

def Alice.deltas (a : Alice) := List.replicate a.k 0 ++ a.extra
def large (g : Game) (a : Alice) := priced g.C a.deltas

/-- True gives row one priority at a tie with the key. -/
def cutoff (g : Game) (p : Priority) (a : Alice) (b : Bob) :=
  if p a b then g.D else g.D - 1

def before (g : Game) (p : Priority) (a : Alice) (b : Bob) :=
  prefixCost (cutoff g p a b - (a.x + b.y)) (large g a)

def KeyPaid (g : Game) (p : Priority) (a : Alice) (b : Bob) : Prop :=
  b.key = true ∧ a.x + b.y + before g p a b ≤ g.B - g.D

instance (g : Game) (p : Priority) (a : Alice) (b : Bob) :
    Decidable (KeyPaid g p a b) := by
  unfold KeyPaid
  infer_instance

def room (g : Game) (p : Priority) (a : Alice) (b : Bob) :=
  if KeyPaid g p a b then g.B - g.D else g.B

def payA (g : Game) (p : Priority) (a : Alice) (b : Bob) :=
  a.x + prefixCost (room g p a b - (a.x + b.y)) (large g a)

def payB (g : Game) (p : Priority) (a : Alice) (b : Bob) :=
  b.y + if KeyPaid g p a b then g.D else 0

def Nash (g : Game) (p : Priority) (a : Alice) (b : Bob) : Prop :=
  LegalA g a ∧ LegalB g b ∧
    (∀ a', LegalA g a' → payA g p a' b ≤ payA g p a b) ∧
    (∀ b', LegalB g b' → payB g p a b' ≤ payB g p a b)

def Unmatched (g : Game) (x : Nat) := x ∈ g.X ∧ ∀ y ∈ g.Y, x + y ≠ g.T

variable {g : Game} {p : Priority} {a : Alice} {b : Bob}

theorem size_bounds (g : Game) :
    g.M + g.S < g.C ∧ g.T < g.C ∧ 2 * g.M + g.P < g.C ∧ 0 < g.C := by
  unfold Game.C
  omega

theorem key_cost (g : Game) : g.D + 1 = g.f * g.C + g.C + g.T := by
  have := size_bounds g
  unfold Game.D
  rw [Nat.succ_mul]
  omega

theorem key_gt (g : Game) : g.S < g.D := by
  have := size_bounds g
  have := key_cost g
  have := g.balance
  have := g.posS
  omega

theorem budget (g : Game) : g.B = g.target + g.S := by
  have := g.balance
  have := key_cost g
  unfold Game.B Game.target Game.q
  rw [Nat.two_mul, Nat.succ_mul, Nat.add_mul]
  omega

theorem remaining (g : Game) : g.B - g.D = g.f * g.C + g.T := by
  unfold Game.B
  omega

theorem early (ha : LegalA g a) (hb : LegalB g b) :
    a.x + b.y < g.D ∧ a.x + b.y ≤ g.B := by
  have := size_bounds g
  have := key_cost g
  have := g.balance
  have := g.posS
  have := g.xBound _ ha.1
  have := g.yBound _ hb.1
  unfold Game.B
  omega

/-- The same payoff results from charging the early projects, buying
    the prefix before the key and then finishing the remaining row. -/
theorem staged_payA (p : Priority) (ha : LegalA g a) (hb : LegalB g b) :
    payA g p a b = a.x + (before g p a b +
      prefixCost (room g p a b - (a.x + b.y) - before g p a b)
        ((large g a).drop (funded (cutoff g p a b - (a.x + b.y)) (large g a)).length)) := by
  have h : before g p a b ≤ room g p a b - (a.x + b.y) := by
    unfold room
    split
    · rename_i hp
      have := hp.2
      omega
    · have := prefix_le (cutoff g p a b - (a.x + b.y)) (large g a)
      have hd : cutoff g p a b ≤ g.B := by
        unfold cutoff Game.B
        split <;> omega
      have := early ha hb
      unfold before
      omega
  exact congrArg (Nat.add a.x) (prefix_resume _ _ _ h)

/-- The test uses only the first f+1 copies. Later increments are arbitrary. -/
theorem pivotal_raw (p : Priority) (hx : a.x ∈ g.X) (hy : b.y ∈ g.Y)
    (hk : g.f + 1 ≤ a.k) :
    KeyPaid g p a b ↔ b.key = true ∧ a.x + b.y = g.T := by
  have hcut : g.D - 1 ≤ cutoff g p a b ∧ cutoff g p a b ≤ g.D := by
    unfold cutoff
    split <;> omega
  have := size_bounds g
  have := key_cost g
  have := g.balance
  have := g.posS
  have := g.xBound _ hx
  have := g.yBound _ hy
  have := g.gap _ hx _ hy
  have hfit : g.f * g.C ≤ cutoff g p a b - (a.x + b.y) := by omega
  unfold KeyPaid before large Alice.deltas
  rw [remaining, priced_plain, plain_block g.f _ _ _ _ (by omega) hfit,
    show a.k - g.f = (a.k - g.f - 1) + 1 by omega,
    List.replicate_succ, List.cons_append, prefix_cons]
  split <;> constructor <;> rintro ⟨hkey, h⟩ <;> exact ⟨hkey, by omega⟩

theorem pivotal (p : Priority) (ha : LegalA g a) (hb : LegalB g b)
    (hk : g.f + 1 ≤ a.k) :
    KeyPaid g p a b ↔ b.key = true ∧ a.x + b.y = g.T :=
  pivotal_raw p ha.1 hb.1 hk

theorem pay_total (p : Priority) (ha : LegalA g a) (hb : LegalB g b) :
    payA g p a b + payB g p a b ≤ g.B := by
  have h := prefix_le (room g p a b - (a.x + b.y)) (large g a)
  have he := early ha hb
  unfold payA payB
  by_cases hp : KeyPaid g p a b
  · have hf := hp.2
    have hd : g.D ≤ g.B := by unfold Game.B; omega
    rw [room, ite_eq_left hp] at h
    rw [room, ite_eq_left hp, ite_eq_left hp]
    omega
  · rw [room, ite_eq_right hp] at h
    rw [room, ite_eq_right hp, ite_eq_right hp]
    omega

theorem no_key_pay (h : ¬ KeyPaid g p a b) : payB g p a b = b.y := by
  rw [payB, ite_eq_right h, Nat.add_zero]

theorem key_gain (h : KeyPaid g p a b) : g.S < payB g p a b := by
  rw [payB, ite_eq_left h]
  have := key_gt g
  omega

theorem deltas_size (a : Alice) :
    a.deltas.length = a.k + a.extra.length ∧ a.deltas.sum = a.extra.sum := by
  unfold Alice.deltas
  rw [List.length_append, List.length_replicate, List.sum_append, zeros_sum, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- A submission of total cost target, for each attainable early total. -/
theorem complete_action {x : Nat} (hx : x ∈ g.X) :
    ∃ a : Alice, LegalA g a ∧ a.x = x ∧ g.f + 1 ≤ a.k ∧
      a.x + (large g a).sum = g.target := by
  obtain ⟨ds, hds, hs⟩ := g.complement x hx
  have hl := (sublist_bounds hds).1
  rw [g.incCount] at hl
  have hq : g.q = 2 * g.f + 1 := rfl
  let a : Alice := ⟨x, g.q - ds.length, ds⟩
  have hk : g.f + 1 ≤ a.k := by change g.f + 1 ≤ g.q - ds.length; omega
  have hlen : a.deltas.length = g.q := by
    rw [(deltas_size a).1]
    change g.q - ds.length + ds.length = g.q
    omega
  refine ⟨a, ⟨hx, Nat.sub_le _ _, hds, ?_⟩, rfl, hk, ?_⟩
  · omega
  · rw [large, priced_sum, hlen, (deltas_size a).2, Game.target]
    change x + (g.q * g.C + ds.sum) = _
    omega

theorem full_pay (hb : LegalB g b) (hc : a.x + (large g a).sum = g.target)
    (hn : ¬ KeyPaid g p a b) : payA g p a b = g.target := by
  have := budget g
  have := g.yBound _ hb.1
  unfold payA room
  rw [ite_eq_right hn, prefix_full _ _ (by omega)]
  exact hc

theorem guaranteeA (p : Priority) (hb : LegalB g b) :
    ∃ a : Alice, LegalA g a ∧ payA g p a b = g.target := by
  obtain ⟨x, hx, z, hz, hne⟩ := g.distinct
  have havoid : ∃ t ∈ g.X, t + b.y ≠ g.T := by
    by_cases h : x + b.y = g.T
    · exact ⟨z, hz, by omega⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨t, ht, hmiss⟩ := havoid
  obtain ⟨a, ha, hax, hk, hc⟩ := complete_action ht
  refine ⟨a, ha, full_pay hb hc ?_⟩
  intro hp
  have he := ((pivotal p ha hb hk).mp hp).2
  rw [hax] at he
  exact hmiss he

def allItems (g : Game) : Bob := ⟨g.S, false⟩

theorem guaranteeB (g : Game) (p : Priority) (a : Alice) :
    LegalB g (allItems g) ∧ payB g p a (allItems g) = g.S := by
  refine ⟨⟨g.maxY, Or.inl g.posS⟩, no_key_pay ?_⟩
  intro hp
  have hf : false = true := hp.1
  contradiction

theorem nash_payoffs (h : Nash g p a b) :
    payA g p a b = g.target ∧ payB g p a b = g.S := by
  obtain ⟨ha, hb, bestA, bestB⟩ := h
  obtain ⟨a', ha', hp⟩ := guaranteeA p hb
  obtain ⟨hb', hs⟩ := guaranteeB g p a
  have := bestA a' ha'
  have := bestB _ hb'
  have := pay_total p ha hb
  have := budget g
  omega

/-- Exactly q large projects are purchased at the target payoff, even when
    Alice submitted additional projects that were not purchased. -/
theorem target_count (ha : LegalA g a) (hp : payA g p a b = g.target) :
    (funded (room g p a b - (a.x + b.y)) (large g a)).length = g.q ∧
      g.f + 1 ≤ a.k := by
  obtain ⟨ps, rs, he, hf⟩ := priced_funded g.C (room g p a b - (a.x + b.y)) a.deltas
  have hl := congrArg List.length he
  have hs := congrArg List.sum he
  rw [List.length_append, (deltas_size a).1] at hl
  rw [List.sum_append, (deltas_size a).2] at hs
  obtain ⟨hel, hes⟩ := sublist_bounds ha.2.2.1
  rw [g.incCount] at hel
  rw [g.incSum] at hes
  have := g.xBound _ ha.1
  have := size_bounds g
  unfold payA prefixCost large Game.target at hp
  rw [hf, priced_sum] at hp
  have hn : ps.length = g.q := by
    rcases Nat.lt_trichotomy ps.length g.q with h | h | h
    · have hm := Nat.mul_le_mul_right g.C (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hm
      omega
    · exact h
    · have hm := Nat.mul_le_mul_right g.C (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hm
      omega
  rw [large, hf, priced, List.length_map]
  have hq : g.q = 2 * g.f + 1 := rfl
  exact ⟨hn, by omega⟩

theorem nash_unmatched (h : Nash g p a b) : Unmatched g a.x := by
  obtain ⟨hp, hs⟩ := nash_payoffs h
  have hk := (target_count h.1 hp).2
  refine ⟨h.1.1, ?_⟩
  intro y hy he
  let b' : Bob := ⟨y, true⟩
  have hb' : LegalB g b' := ⟨hy, Or.inr rfl⟩
  have hg := key_gain ((pivotal p h.1 hb' hk).mpr ⟨rfl, he⟩)
  have := h.2.2.2 b' hb'
  omega

theorem unmatched_nash (p : Priority) {x : Nat} (hx : Unmatched g x) :
    ∃ a : Alice, a.x = x ∧ Nash g p a (allItems g) := by
  obtain ⟨a, ha, hax, hk, hc⟩ := complete_action hx.1
  have hnone : ∀ b, LegalB g b → ¬ KeyPaid g p a b := by
    intro b hb hkey
    have he := ((pivotal p ha hb hk).mp hkey).2
    rw [hax] at he
    exact hx.2 _ hb.1 he
  obtain ⟨hb, hs⟩ := guaranteeB g p a
  have hp := full_pay hb hc (hnone _ hb)
  refine ⟨a, hax, ha, hb, ?_, ?_⟩
  · intro a' ha'
    have := (guaranteeB g p a').2
    have := pay_total p ha' hb
    have := budget g
    omega
  · intro b' hb'
    rw [no_key_pay (hnone b' hb'), hs]
    exact g.yBound _ hb'.1

theorem equilibrium_totals (g : Game) (p : Priority) (x : Nat) :
    (∃ (a : Alice) (b : Bob), a.x = x ∧ Nash g p a b) ↔ Unmatched g x := by
  constructor
  · rintro ⟨a, b, rfl, h⟩
    exact nash_unmatched h
  · intro hx
    obtain ⟨a, ha, h⟩ := unmatched_nash p hx
    exact ⟨a, allItems g, ha, h⟩

theorem equilibrium_iff (g : Game) (p : Priority) :
    (∃ a b, Nash g p a b) ↔ ∃ x ∈ g.X, ∀ y ∈ g.Y, x + y ≠ g.T := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a.x, nash_unmatched h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, _, h⟩ := unmatched_nash p (g := g) (x := x) hx
    exact ⟨a, allItems g, h⟩

end KeySubmission

#print axioms KeySubmission.funded
#print axioms KeySubmission.prefixCost
#print axioms KeySubmission.priced
#print axioms KeySubmission.Game
#print axioms KeySubmission.Game.C
#print axioms KeySubmission.Game.q
#print axioms KeySubmission.Game.D
#print axioms KeySubmission.Game.B
#print axioms KeySubmission.Game.target
#print axioms KeySubmission.Alice
#print axioms KeySubmission.Bob
#print axioms KeySubmission.Priority
#print axioms KeySubmission.LegalA
#print axioms KeySubmission.LegalB
#print axioms KeySubmission.Alice.deltas
#print axioms KeySubmission.large
#print axioms KeySubmission.cutoff
#print axioms KeySubmission.before
#print axioms KeySubmission.KeyPaid
#print axioms KeySubmission.room
#print axioms KeySubmission.payA
#print axioms KeySubmission.payB
#print axioms KeySubmission.Nash
#print axioms KeySubmission.Unmatched
#print axioms KeySubmission.allItems
