import Init
import Lean.Elab.Tactic.Omega

/-!
# The ordered project game

Each position in a cost list is a distinct project. A mask makes one independent
Boolean decision per position. The early and late masks have the same index
list, but neither constrains the other. Choices that the scan will skip are
allowed. Only the empty submission is illegal for either player.

The game starts with numerical lists. The final equivalence concerns subset
sums of these lists. It does not assume a formula encoding, any election rule,
or a complexity-theoretic reduction.
-/

namespace OrderedSubmission

inductive Mask : List Nat → Type where
  | nil : Mask []
  | cons {c : Nat} {cs : List Nat} (chosen : Bool) (rest : Mask cs) : Mask (c :: cs)

namespace Mask

def costs : {cs : List Nat} → Mask cs → List Nat
  | [], .nil => []
  | c :: _, .cons chosen rest => if chosen then c :: costs rest else costs rest

def total {cs : List Nat} (m : Mask cs) : Nat := m.costs.sum

def empty : (cs : List Nat) → Mask cs
  | [] => .nil
  | _ :: cs => .cons false (empty cs)

def full : (cs : List Nat) → Mask cs
  | [] => .nil
  | _ :: cs => .cons true (full cs)

def complement : {cs : List Nat} → Mask cs → Mask cs
  | [], .nil => .nil
  | _ :: _, .cons chosen rest => .cons (!chosen) (complement rest)

private theorem full_costs (cs : List Nat) : (full cs).costs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [full, costs, ih]

theorem total_complement {cs : List Nat} (m : Mask cs) :
    m.total + m.complement.total = cs.sum := by
  unfold total
  induction m with
  | nil => rfl
  | cons chosen rest ih =>
    cases chosen <;> simp [costs, complement] <;> omega

private theorem bound {cs : List Nat} (m : Mask cs) : m.total ≤ cs.sum := by
  have := total_complement m
  omega

private theorem selected {cs : List Nat} (m : Mask cs) {v : Nat} (h : v ∈ m.costs) :
    v ∈ cs := by
  induction m with
  | nil => simp [costs] at h
  | @cons c cs chosen rest ih =>
    cases chosen with
    | false =>
      exact List.mem_cons_of_mem c (ih h)
    | true =>
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem c (ih h)

end Mask

/-- The source construction has a positive item sum since it includes
at least the two variable projects of a distinguished bit. -/
structure Game where
  bits : List Nat
  items : List Nat
  T : Nat
  T_pos : 0 < T
  T_mod : T % 4 = 0
  M_pos : 0 < bits.sum
  S_pos : 0 < items.sum
  bits_ok : ∀ d ∈ bits, 0 < d ∧ d % 4 = 0
  items_ok : ∀ w ∈ items, 2 * bits.sum + 2 < w ∧ w % 4 = 0

namespace Game

def M (g : Game) : Nat := g.bits.sum
def S (g : Game) : Nat := g.items.sum
def A (g : Game) : Nat := 2 * g.M + 2
def b (g : Game) : Nat := g.T + g.S
def B (g : Game) : Nat := g.A + g.b
def K (g : Game) : Nat := g.A + g.S

end Game

structure Alice (g : Game) where
  early : Mask g.bits
  reserve : Bool
  shield : Bool
  bonus : Bool
  late : Mask g.bits

structure Bob (g : Game) where
  base : Bool
  items : Mask g.items
  key : Bool

variable {g : Game}

def Alice.Legal (a : Alice g) : Prop :=
  a.early.costs ≠ [] ∨ a.reserve = true ∨ a.shield = true ∨ a.bonus = true ∨
    a.late.costs ≠ []

def Bob.Legal (z : Bob g) : Prop :=
  z.base = true ∨ z.items.costs ≠ [] ∨ z.key = true

def offer (chosen : Bool) (c : Nat) : List Nat := if chosen then [c] else []

def Alice.first (a : Alice g) : List Nat :=
  a.early.costs ++ offer a.reserve (g.M + 1)

def Bob.second (z : Bob g) : List Nat :=
  offer z.base g.b ++ z.items.costs

def Alice.third (a : Alice g) : List Nat := offer a.shield (g.K + 1)

def Bob.fourth (z : Bob g) : List Nat := offer z.key g.K

def Alice.fifth (a : Alice g) : List Nat :=
  offer a.bonus (g.M + 2) ++ a.late.costs

/-- Greedily spend a single owner's block. An unaffordable entry is
skipped and scanning continues with the same balance. -/
def spend : Nat → List Nat → Nat
  | _, [] => 0
  | r, c :: cs =>
    if c ≤ r then c + spend (r - c) cs else spend r cs

private theorem spend_bound (r : Nat) (cs : List Nat) : spend r cs ≤ r := by
  induction cs generalizing r with
  | nil => simp [spend]
  | cons c cs ih =>
    rw [spend]
    split
    · have := ih (r - c)
      omega
    · exact ih r

private theorem spend_fits {r : Nat} {cs : List Nat} (h : cs.sum ≤ r) :
    spend r cs = cs.sum := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    rw [List.sum_cons] at h
    rw [spend, ite_eq_left (show c ≤ r by omega), ih (show cs.sum ≤ r - c by omega)]
    rfl

private theorem spend_none (r : Nat) (cs : List Nat) (h : ∀ c ∈ cs, r < c) :
    spend r cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    rw [spend, ite_eq_right (by omega)]
    exact ih fun v hv => h v (List.mem_cons_of_mem c hv)

private theorem spend_offer (r c : Nat) (chosen : Bool) :
    spend r (offer chosen c) = if chosen = true ∧ c ≤ r then c else 0 := by
  cases chosen <;> simp [offer, spend]

private theorem sum_mod (cs : List Nat) (h : ∀ c ∈ cs, c % 4 = 0) : cs.sum % 4 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ht := ih fun v hv => h v (List.mem_cons_of_mem c hv)
    rw [List.sum_cons]
    omega

private theorem spend_mod (r : Nat) (cs : List Nat) (h : ∀ c ∈ cs, c % 4 = 0) :
    spend r cs % 4 = 0 := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ht := fun s => ih s (fun v hv => h v (List.mem_cons_of_mem c hv))
    rw [spend]
    split
    · have := ht (r - c)
      omega
    · exact ht r

private def blocks (budget : Nat) (l₁ l₂ l₃ l₄ l₅ : List Nat) : Nat × Nat :=
  let p := spend budget l₁
  let q := spend (budget - p) l₂
  let u := spend (budget - p - q) l₃
  let v := spend (budget - p - q - u) l₄
  let w := spend (budget - p - q - u - v) l₅
  (p + u + w, q + v)

def payoff (a : Alice g) (z : Bob g) : Nat × Nat :=
  blocks g.B a.first z.second a.third z.fourth a.fifth

/-- An independent project-by-project specification of the same scan. -/
inductive Owner where
  | alice
  | bob

def credit (owner : Owner) (cost : Nat) (tail : Nat × Nat) : Nat × Nat :=
  match owner with
  | .alice => (cost + tail.1, tail.2)
  | .bob => (tail.1, cost + tail.2)

def scan : Nat → List (Owner × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | r, (owner, c) :: rest =>
    if c ≤ r then credit owner c (scan (r - c) rest) else scan r rest

def priority (a : Alice g) (z : Bob g) : List (Owner × Nat) :=
  a.first.map (Prod.mk Owner.alice) ++
  z.second.map (Prod.mk Owner.bob) ++
  a.third.map (Prod.mk Owner.alice) ++
  z.fourth.map (Prod.mk Owner.bob) ++
  a.fifth.map (Prod.mk Owner.alice)

private theorem scan_block (r : Nat) (owner : Owner) (cs : List Nat)
    (rest : List (Owner × Nat)) :
    scan r (cs.map (Prod.mk owner) ++ rest) =
      credit owner (spend r cs) (scan (r - spend r cs) rest) := by
  induction cs generalizing r with
  | nil => cases owner <;> simp [spend, credit]
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, scan, spend]
    by_cases h : c ≤ r
    · rw [ite_eq_left h, ite_eq_left h, ih, Nat.sub_sub]
      cases owner <;> simp [credit, Nat.add_assoc]
    · rw [ite_eq_right h, ite_eq_right h, ih]

private theorem scan_last (r : Nat) (owner : Owner) (cs : List Nat) :
    scan r (cs.map (Prod.mk owner)) = credit owner (spend r cs) (0, 0) := by
  simpa [scan] using scan_block r owner cs []

theorem payoff_eq_scan (a : Alice g) (z : Bob g) :
    payoff a z = scan g.B (priority a z) := by
  simp only [priority, List.append_assoc, scan_block, scan_last, credit, Nat.add_zero,
    payoff, blocks, Nat.add_assoc]

private theorem cost_le_sum {cs : List Nat} {c : Nat} (hc : c ∈ cs) : c ≤ cs.sum := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hc with h | h
    · omega
    · have := ih h
      omega

private theorem offered_cost {c d : Nat} {chosen : Bool} (hc : c ∈ offer chosen d) :
    c = d := by
  cases chosen with
  | false => simp [offer] at hc
  | true => simpa [offer] using hc

/-- Every project in the submitted sequence has a positive cost and is
individually affordable at the initial budget. -/
theorem project_bounds (a : Alice g) (z : Bob g) {p : Owner × Nat}
    (hp : p ∈ priority a z) : 0 < p.2 ∧ p.2 ≤ g.B := by
  have hA : g.A = 2 * g.M + 2 := rfl
  have hB : g.B = g.A + g.b := rfl
  have hb : g.b = g.T + g.S := rfl
  have hK : g.K = g.A + g.S := rfl
  have ht := g.T_pos
  have hbits : ∀ c ∈ g.bits, 0 < c ∧ c ≤ g.B := by
    intro c hc
    have hm : c ≤ g.M := cost_le_sum hc
    exact ⟨(g.bits_ok c hc).1, by omega⟩
  simp only [priority, List.append_assoc, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rcases List.mem_append.mp hc with hd | hd
    · exact hbits c (a.early.selected hd)
    · have : c = g.M + 1 := offered_cost hd
      omega
  · rcases List.mem_append.mp hc with hw | hw
    · have : c = g.b := offered_cost hw
      omega
    · have hi := z.items.selected hw
      have hlarge : g.A < c := (g.items_ok c hi).1
      have hsmall : c ≤ g.S := cost_le_sum hi
      omega
  · have : c = g.K + 1 := offered_cost hc
    omega
  · have : c = g.K := offered_cost hc
    omega
  · rcases List.mem_append.mp hc with hd | hd
    · have : c = g.M + 2 := offered_cost hd
      omega
    · exact hbits c (a.late.selected hd)

structure Equilibrium (a : Alice g) (z : Bob g) : Prop where
  aliceLegal : a.Legal
  bobLegal : z.Legal
  aliceBest : ∀ a' : Alice g, a'.Legal → (payoff a' z).1 ≤ (payoff a z).1
  bobBest : ∀ z' : Bob g, z'.Legal → (payoff a z').2 ≤ (payoff a z).2

private theorem blocks_bound (budget : Nat) (l₁ l₂ l₃ l₄ l₅ : List Nat) :
    (blocks budget l₁ l₂ l₃ l₄ l₅).1 + (blocks budget l₁ l₂ l₃ l₄ l₅).2 ≤ budget := by
  let p := spend budget l₁
  let q := spend (budget - p) l₂
  let u := spend (budget - p - q) l₃
  let v := spend (budget - p - q - u) l₄
  let w := spend (budget - p - q - u - v) l₅
  have hp : p ≤ budget := spend_bound _ _
  have hq : q ≤ budget - p := spend_bound _ _
  have hu : u ≤ budget - p - q := spend_bound _ _
  have hv : v ≤ budget - p - q - u := spend_bound _ _
  have hw : w ≤ budget - p - q - u - v := spend_bound _ _
  change (p + u + w) + (q + v) ≤ budget
  omega

private theorem budget_bound (a : Alice g) (z : Bob g) :
    (payoff a z).1 + (payoff a z).2 ≤ g.B :=
  blocks_bound _ _ _ _ _ _

private theorem first_sum (a : Alice g) :
    a.first.sum = a.early.total + if a.reserve then g.M + 1 else 0 := by
  unfold Alice.first Mask.total
  rw [List.sum_append]
  cases a.reserve <;> simp [offer]

private theorem first_bound (a : Alice g) : a.first.sum < g.A := by
  have h : a.early.total ≤ g.M := a.early.bound
  rw [first_sum, Game.A]
  split <;> omega

private theorem first_paid (a : Alice g) : spend g.B a.first = a.first.sum := by
  have := first_bound a
  apply spend_fits
  unfold Game.B
  omega

private theorem alice_floor (a : Alice g) (z : Bob g) : a.first.sum ≤ (payoff a z).1 := by
  simp only [payoff, blocks, first_paid]
  omega

private theorem item_bound (z : Bob g) : z.items.total ≤ g.S := z.items.bound

private theorem item_lt_base (z : Bob g) : z.items.total < g.b := by
  have := item_bound z
  have := g.T_pos
  unfold Game.b
  omega

private theorem key_large (g : Game) : g.A < g.K := by
  have h : 0 < g.S := g.S_pos
  unfold Game.K
  omega

private theorem second_base (a : Alice g) (z : Bob g) (hb : z.base = true) :
    spend (g.B - a.first.sum) z.second = g.b := by
  have ha := first_bound a
  have hB : g.B = g.A + g.b := rfl
  have hfit : g.b ≤ g.B - a.first.sum := by omega
  have hskip : spend (g.B - a.first.sum - g.b) z.items.costs = 0 := by
    apply spend_none
    intro w hw
    have hw' : g.A < w := (g.items_ok w (z.items.selected hw)).1
    omega
  simp [Bob.second, hb, offer, spend, hfit, hskip]

/-- The submitted baseline is always funded. It also excludes every other
Bob project and the shield, regardless of all other submissions. -/
theorem baseline_payoff (a : Alice g) (z : Bob g) (hb : z.base = true) :
    payoff a z = (a.first.sum + spend (g.A - a.first.sum) a.fifth, g.b) := by
  have hB : g.B = g.A + g.b := rfl
  have hK := key_large g
  have hr : g.B - a.first.sum - g.b = g.A - a.first.sum := by omega
  have h₃ : spend (g.A - a.first.sum) a.third = 0 := by
    rw [Alice.third, spend_offer, ite_eq_right (by omega)]
  have h₄ : spend (g.A - a.first.sum) z.fourth = 0 := by
    rw [Bob.fourth, spend_offer, ite_eq_right (by omega)]
  simp only [payoff, blocks, first_paid, second_base a z hb, hr, h₃, h₄, Nat.sub_zero,
    Nat.add_zero]

private theorem second_items (a : Alice g) (z : Bob g) (hb : z.base = false) :
    spend (g.B - a.first.sum) z.second = z.items.total := by
  have ha := first_bound a
  have hy := item_lt_base z
  have hB : g.B = g.A + g.b := rfl
  have hfit : z.items.total ≤ g.B - a.first.sum := by omega
  have heq : z.second = z.items.costs := by simp [Bob.second, hb, offer]
  rw [heq]
  exact spend_fits hfit

private theorem without_base (a : Alice g) (z : Bob g) (hb : z.base = false) :
    (payoff a z).2 = z.items.total +
      spend (g.B - a.first.sum - z.items.total -
        spend (g.B - a.first.sum - z.items.total) a.third) z.fourth := by
  simp only [payoff, blocks, first_paid, second_items a z hb]

private theorem bob_options (a : Alice g) (z : Bob g) (hb : z.base = false) :
    (payoff a z).2 = z.items.total ∨ (payoff a z).2 = z.items.total + g.K := by
  rw [without_base a z hb, Bob.fourth, spend_offer]
  split <;> omega

/-- The first disjunct works even when the shield is omitted. In that case
a smaller total can also work if Bob earns more than his baseline. -/
def Beats (a : Alice g) (y : Mask g.items) : Prop :=
  a.first.sum + y.total = g.T ∨
    (a.shield = false ∧ a.first.sum + y.total < g.T ∧ g.b < y.total + g.K)

private theorem key_test (g : Game) (c y : Nat) (s k : Bool)
    (hc : c < g.A) (hy : y < g.b) :
    g.b < y + spend (g.B - c - y - spend (g.B - c - y) (offer s (g.K + 1))) (offer k g.K) ↔
      k = true ∧ (c + y = g.T ∨ (s = false ∧ c + y < g.T ∧ g.b < y + g.K)) := by
  have hB : g.B = g.A + g.b := rfl
  have hK : g.K + g.T = g.B := by
    unfold Game.K Game.B Game.b
    omega
  have hlarge := key_large g
  cases s <;> cases k <;> simp [offer, spend] <;>
    (try split) <;> (try split) <;> omega

/-- A test for every submission, including ones that fail to improve.
It also covers the case when Alice omits the shield. -/
theorem profitable_iff (a : Alice g) (z : Bob g) :
    g.b < (payoff a z).2 ↔ z.base = false ∧ z.key = true ∧ Beats a z.items := by
  cases hb : z.base with
  | true => simp [baseline_payoff a z hb]
  | false =>
    rw [without_base a z hb]
    simp only [true_and]
    exact key_test g _ _ _ _ (first_bound a) (item_lt_base z)

private theorem M_mod (g : Game) : g.M % 4 = 0 :=
  sum_mod g.bits fun d hd => (g.bits_ok d hd).2

private theorem S_mod (g : Game) : g.S % 4 = 0 :=
  sum_mod g.items fun w hw => (g.items_ok w hw).2

private theorem A_mod (g : Game) : g.A % 4 = 2 := by
  have := M_mod g
  unfold Game.A
  omega

private theorem b_mod (g : Game) : g.b % 4 = 0 := by
  have := S_mod g
  have := g.T_mod
  unfold Game.b
  omega

private theorem K_mod (g : Game) : g.K % 4 = 2 := by
  have := A_mod g
  have := S_mod g
  unfold Game.K
  omega

private theorem bits_mod (m : Mask g.bits) : m.total % 4 = 0 :=
  sum_mod m.costs fun d hd => (g.bits_ok d (m.selected hd)).2

private theorem late_mod (m : Mask g.bits) (r : Nat) : spend r m.costs % 4 = 0 :=
  spend_mod r m.costs fun d hd => (g.bits_ok d (m.selected hd)).2

private theorem items_mod (m : Mask g.items) : m.total % 4 = 0 :=
  sum_mod m.costs fun w hw => (g.items_ok w (m.selected hw)).2

def baseline (g : Game) : Bob g := ⟨true, Mask.empty g.items, false⟩

def challenge (y : Mask g.items) : Bob g := ⟨false, y, true⟩

private def secure (g : Game) : Alice g :=
  ⟨Mask.full g.bits, true, false, false, Mask.empty g.bits⟩

private theorem secure_sum (g : Game) : (secure g).first.sum + 1 = g.A := by
  rw [first_sum]
  simp only [secure, Mask.total, Mask.full_costs, Game.A, Game.M, ite_true]
  omega

private theorem equilibrium_interval (a : Alice g) (z : Bob g) (h : Equilibrium a z) :
    g.b ≤ (payoff a z).2 ∧ (payoff a z).2 ≤ g.b + 1 := by
  have h₁ := h.aliceBest (secure g) (.inr (.inl rfl))
  have h₂ := h.bobBest (baseline g) (.inl rfl)
  rw [baseline_payoff a (baseline g) rfl] at h₂
  have hs := secure_sum g
  have hf := alice_floor (secure g) z
  have hb := budget_bound a z
  have hB : g.B = g.A + g.b := rfl
  change g.b ≤ (payoff a z).2 at h₂
  omega

theorem equilibrium_base (a : Alice g) (z : Bob g) (h : Equilibrium a z) : z.base = true := by
  have hi := equilibrium_interval a z h
  cases hb : z.base with
  | true => rfl
  | false =>
    rcases bob_options a z hb with ho | ho
    · have := item_lt_base z
      omega
    · have := b_mod g
      have := K_mod g
      have := items_mod (g := g) z.items
      omega

/-- The shield and the late bonus are both offered. The late mask selects
exactly the positions missing from the early mask. -/
def realize (x : Mask g.bits) : Alice g :=
  ⟨x, false, true, true, x.complement⟩

private theorem realize_first (x : Mask g.bits) : (realize (g := g) x).first.sum = x.total := by
  rw [first_sum]
  simp [realize]

theorem realize_payoff (x : Mask g.bits) (z : Bob g) (hb : z.base = true) :
    payoff (realize x) z = (g.A, g.b) := by
  have hc : x.total + x.complement.total = g.M := x.total_complement
  have hl : (realize (g := g) x).fifth.sum = g.M + 2 + x.complement.total := by
    simp [realize, Alice.fifth, offer, Mask.total]
  have he : x.total + (realize (g := g) x).fifth.sum = g.A := by
    rw [hl, Game.A]
    omega
  have hf : (realize (g := g) x).fifth.sum ≤ g.A - x.total := by omega
  rw [baseline_payoff _ _ hb, realize_first, spend_fits hf, he]

theorem equilibrium_payoff (a : Alice g) (z : Bob g) (h : Equilibrium a z) :
    payoff a z = (g.A, g.b) := by
  have hb := equilibrium_base a z h
  have hbest := h.aliceBest (realize a.early) (.inr (.inr (.inl rfl)))
  rw [realize_payoff _ _ hb] at hbest
  have hu := budget_bound a z
  rw [baseline_payoff _ _ hb] at hbest hu ⊢
  have hB : g.B = g.A + g.b := rfl
  simp only [Prod.mk.injEq, and_true]
  omega

/-- Extra late submissions may fail. The condition refers to what was
actually funded in the greedy late scan. -/
def Fills (a : Alice g) : Prop :=
  a.reserve = false ∧ a.bonus = true ∧
    spend (g.M - a.early.total) a.late.costs = g.M - a.early.total

private theorem short_without_bonus (a : Alice g) (r : Nat) :
    a.first.sum + spend r a.late.costs ≠ g.A := by
  have hx := bits_mod (g := g) a.early
  have hl := late_mod (g := g) a.late r
  have hm := M_mod g
  have ha := A_mod g
  rw [first_sum]
  split <;> omega

private theorem fills_iff (a : Alice g) :
    a.first.sum + spend (g.A - a.first.sum) a.fifth = g.A ↔ Fills a := by
  have hA : g.A = 2 * g.M + 2 := rfl
  have hx : a.early.total ≤ g.M := a.early.bound
  have hshort := short_without_bonus a (g.A - a.first.sum)
  cases hd : a.bonus with
  | false =>
    have hs : a.fifth = a.late.costs := by simp [Alice.fifth, hd, offer]
    rw [hs]
    simp [Fills, hd, hshort]
  | true =>
    have hs : a.fifth = (g.M + 2) :: a.late.costs := by simp [Alice.fifth, hd, offer]
    rw [hs, spend]
    cases hr : a.reserve with
    | true =>
      have he : a.first.sum = a.early.total + (g.M + 1) := by simp [first_sum, hr]
      have hfail : ¬ g.M + 2 ≤ g.A - a.first.sum := by omega
      rw [ite_eq_right hfail]
      simp [Fills, hr, hshort]
    | false =>
      have he : a.first.sum = a.early.total := by simp [first_sum, hr]
      have hfit : g.M + 2 ≤ g.A - a.first.sum := by omega
      have hr' : g.A - a.first.sum - (g.M + 2) = g.M - a.early.total := by omega
      rw [ite_eq_left hfit, hr']
      simp only [Fills, hr, hd, true_and]
      omega

/-- A characterization even for arbitrary unsuccessful extra submissions.
The alternatives in 'Beats' include all possible profitable deviations when
Alice leaves out the shield. -/
theorem equilibrium_iff (a : Alice g) (z : Bob g) :
    Equilibrium a z ↔ z.base = true ∧ Fills a ∧ ∀ y : Mask g.items, ¬ Beats a y := by
  constructor
  · intro h
    have hb := equilibrium_base a z h
    have hp := equilibrium_payoff a z h
    have hfill : Fills a := by
      apply (fills_iff a).mp
      rw [baseline_payoff _ _ hb] at hp
      exact congrArg Prod.fst hp
    refine ⟨hb, hfill, ?_⟩
    intro y hy
    have hl : (challenge (g := g) y).Legal := .inr (.inr rfl)
    have hbest := h.bobBest (challenge y) hl
    rw [hp] at hbest
    have hwin := (profitable_iff a (challenge y)).mpr ⟨rfl, rfl, hy⟩
    exact (Nat.not_lt_of_ge hbest) hwin
  · rintro ⟨hb, hfill, hnone⟩
    have hp : payoff a z = (g.A, g.b) := by
      rw [baseline_payoff _ _ hb, (fills_iff a).mpr hfill]
    refine ⟨.inr (.inr (.inr (.inl hfill.2.1))), .inl hb, ?_, ?_⟩
    · intro a' _
      have hbudget := budget_bound a' z
      rw [baseline_payoff _ _ hb] at hbudget
      rw [hp, baseline_payoff _ _ hb]
      have hB : g.B = g.A + g.b := rfl
      omega
    · intro z' _
      rw [hp]
      apply Nat.le_of_not_lt
      intro hwin
      exact hnone z'.items ((profitable_iff a z').mp hwin).2.2

def NoMatch (g : Game) (x : Nat) : Prop :=
  ∀ y : Mask g.items, x + y.total ≠ g.T

private theorem no_match_of_equilibrium (a : Alice g) (z : Bob g) (h : Equilibrium a z) :
    NoMatch g a.early.total := by
  obtain ⟨_, hfill, hnone⟩ := (equilibrium_iff a z).mp h
  have hc : a.first.sum = a.early.total := by simp [first_sum, hfill.1]
  intro y hy
  apply hnone y
  exact .inl (by rw [hc]; exact hy)

theorem realize_equilibrium_iff (x : Mask g.bits) :
    Equilibrium (realize (g := g) x) (baseline g) ↔ NoMatch g x.total := by
  constructor
  · exact no_match_of_equilibrium _ _
  · intro hnone
    have hfill : Fills (realize (g := g) x) := by
      apply (fills_iff _).mp
      have hp := realize_payoff x (baseline g) rfl
      rw [baseline_payoff _ _ rfl] at hp
      exact congrArg Prod.fst hp
    refine (equilibrium_iff _ _).mpr ⟨rfl, hfill, ?_⟩
    intro y hy
    rcases hy with heq | hsmall
    · rw [realize_first] at heq
      exact hnone y heq
    · exact Bool.noConfusion hsmall.1

/-- Equality of the two sets of early patterns, before projecting to costs. -/
theorem equilibrium_at_iff (x : Mask g.bits) :
    (∃ (a : Alice g) (z : Bob g), a.early = x ∧ Equilibrium a z) ↔ NoMatch g x.total := by
  constructor
  · rintro ⟨a, z, rfl, h⟩
    exact no_match_of_equilibrium _ _ h
  · intro h
    exact ⟨realize x, baseline g, rfl, (realize_equilibrium_iff (g := g) x).mpr h⟩

def Attainable (cs : List Nat) (x : Nat) : Prop := ∃ m : Mask cs, m.total = x

/-- The numerical equivalence uses precisely the feasible subset totals on
each side. Both quantifiers range over all sums, including zero. -/
theorem pure_equilibrium_iff (g : Game) :
    (∃ (a : Alice g) (z : Bob g), Equilibrium a z) ↔
      ∃ x : Nat, Attainable g.bits x ∧
        ∀ y : Nat, Attainable g.items y → x + y ≠ g.T := by
  constructor
  · rintro ⟨a, z, h⟩
    refine ⟨a.early.total, ⟨a.early, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact no_match_of_equilibrium a z h y
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    have hnone : NoMatch g x.total := fun y => h y.total ⟨y, rfl⟩
    exact ⟨realize x, baseline g, (realize_equilibrium_iff (g := g) x).mpr hnone⟩

/-- The printed construction uses the coefficients in this order. -/
def bitCosts (r : Nat) : List Nat := (List.range r).map (fun i => 4 * 2 ^ i)

private theorem bitCosts_step (r : Nat) :
    bitCosts (r + 1) = bitCosts r ++ [4 * 2 ^ r] := by
  simp [bitCosts, List.range_succ]

private theorem bitCosts_next (r : Nat) : (bitCosts r).sum + 4 = 4 * 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [bitCosts_step, List.sum_append, List.sum_cons, List.sum_nil, Nat.pow_succ]
    omega

theorem bitCosts_sum (r : Nat) : (bitCosts r).sum = 4 * (2 ^ r - 1) := by
  have := bitCosts_next r
  omega

private def extend (d : Nat) (chosen : Bool) :
    {cs : List Nat} → Mask cs → Mask (cs ++ [d])
  | [], .nil => .cons chosen .nil
  | _ :: _, .cons b m => .cons b (extend d chosen m)

private theorem extend_total (d : Nat) (chosen : Bool) {cs : List Nat} (m : Mask cs) :
    (extend d chosen m).total = m.total + if chosen then d else 0 := by
  unfold Mask.total
  induction m with
  | nil => cases chosen <;> simp [extend, Mask.costs]
  | cons b m ih =>
    cases b <;> simp [extend, Mask.costs, ih, Nat.add_assoc]

private theorem bitCosts_complete (r x : Nat) (hx : x ≤ (bitCosts r).sum) (hm : x % 4 = 0) :
    Attainable (bitCosts r) x := by
  induction r generalizing x with
  | zero =>
    change x ≤ 0 at hx
    exact ⟨.nil, (Nat.eq_zero_of_le_zero hx).symm⟩
  | succ r ih =>
    rw [bitCosts_step] at hx ⊢
    rw [List.sum_append, List.sum_cons, List.sum_nil] at hx
    by_cases h : x ≤ (bitCosts r).sum
    · obtain ⟨m, he⟩ := ih x h hm
      refine ⟨extend _ false m, ?_⟩
      simp [extend_total, he]
    · have hnext := bitCosts_next r
      have hd : 4 * 2 ^ r ≤ x := by omega
      obtain ⟨m, he⟩ := ih (x - 4 * 2 ^ r) (by omega) (by omega)
      refine ⟨extend _ true m, ?_⟩
      rw [extend_total, he, ite_eq_left rfl]
      omega

theorem bitCosts_attainable_iff (r x : Nat) :
    Attainable (bitCosts r) x ↔ x ≤ 4 * (2 ^ r - 1) ∧ x % 4 = 0 := by
  rw [← bitCosts_sum r]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m.bound, sum_mod m.costs ?_⟩
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (m.selected hd)
    omega
  · exact fun h => bitCosts_complete r x h.1 h.2

/-- For the binary coefficients the domain of x is an explicit interval
of multiples of four. No assumption about coverage by masks is needed. -/
theorem binary_equilibrium_iff (g : Game) (r : Nat) (hbits : g.bits = bitCosts r) :
    (∃ (a : Alice g) (z : Bob g), Equilibrium a z) ↔
      ∃ x : Nat, (x ≤ 4 * (2 ^ r - 1) ∧ x % 4 = 0) ∧
        ∀ y : Nat, Attainable g.items y → x + y ≠ g.T := by
  rw [pure_equilibrium_iff, hbits]
  simp only [bitCosts_attainable_iff]

end OrderedSubmission

#print axioms OrderedSubmission.Mask
#print axioms OrderedSubmission.Mask.costs
#print axioms OrderedSubmission.Mask.total
#print axioms OrderedSubmission.Mask.empty
#print axioms OrderedSubmission.Mask.full
#print axioms OrderedSubmission.Mask.complement
#print axioms OrderedSubmission.Game
#print axioms OrderedSubmission.Game.M
#print axioms OrderedSubmission.Game.S
#print axioms OrderedSubmission.Game.A
#print axioms OrderedSubmission.Game.b
#print axioms OrderedSubmission.Game.B
#print axioms OrderedSubmission.Game.K
#print axioms OrderedSubmission.Alice
#print axioms OrderedSubmission.Bob
#print axioms OrderedSubmission.Alice.Legal
#print axioms OrderedSubmission.Bob.Legal
#print axioms OrderedSubmission.offer
#print axioms OrderedSubmission.Alice.first
#print axioms OrderedSubmission.Bob.second
#print axioms OrderedSubmission.Alice.third
#print axioms OrderedSubmission.Bob.fourth
#print axioms OrderedSubmission.Alice.fifth
#print axioms OrderedSubmission.spend
#print axioms OrderedSubmission.payoff
#print axioms OrderedSubmission.Owner
#print axioms OrderedSubmission.credit
#print axioms OrderedSubmission.scan
#print axioms OrderedSubmission.priority
#print axioms OrderedSubmission.Equilibrium
#print axioms OrderedSubmission.Beats
#print axioms OrderedSubmission.baseline
#print axioms OrderedSubmission.challenge
#print axioms OrderedSubmission.realize
#print axioms OrderedSubmission.Fills
#print axioms OrderedSubmission.NoMatch
#print axioms OrderedSubmission.Attainable
#print axioms OrderedSubmission.bitCosts
