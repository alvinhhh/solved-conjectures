import DuelExact

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-- The three-appearance policy can use one bias when the prescribed
matching size is congruent to one modulo four. -/
inductive Mode where
  | two
  | evenCase
  | special
deriving DecidableEq

def cap : Mode → ℕ
  | .two => 2
  | _ => 3

/-- A new label becomes light if paired with a label already seen once. -/
inductive Tag where
  | fresh
  | regular
  | light
  | old
deriving DecidableEq

def once : Tag → Bool
  | .regular | .light => true
  | _ => false

def advance : Tag → Bool → Tag
  | .fresh, true => .light
  | .fresh, false => .regular
  | _, _ => .old

def seen (U : Block) (m : ℕ → Tag) : Bool :=
  decide (∃ j ∈ U, once (m j) = true)

def mark : History → ℕ → Tag
  | [], _ => .fresh
  | U::h, i => if i ∈ U then
      advance (mark h i) (seen (U.erase i) (mark h))
    else mark h i

def finalTurn (p : Mode) (x : Tag) : Bool :=
  x == .old || (p == .two && once x)

def chance (p : Mode) (x y : Tag) : ℝ :=
  if finalTurn p x && !finalTurn p y then 0
  else if finalTurn p y && !finalTurn p x then 1
  else if p = .special ∧ x = .fresh ∧ y = .regular then 4/7
  else if p = .special ∧ x = .regular ∧ y = .fresh then 3/7
  else 1/2

def weight (p : Mode) : Tag → ℝ
  | .fresh => 1
  | .light => if p = .special then 2/7 else if p = .two then 1/2 else 1/4
  | _ => 1/2

variable {p : Mode} {h : History} {i j : ℕ} {U : Block}

theorem mark_out (h : History) (hi : i ∉ U) : mark (U::h) i = mark h i := by
  rw [mark,ite_eq_right hi]

theorem mark_pair (h : History) (ne : i ≠ j) :
    mark ({i,j}::h) i = advance (mark h i) (once (mark h j)) := by
  have he : ({i,j} : Block).erase i = {j} := by
    ext a
    simp only [mem_erase,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨hn,ha⟩ => ha.resolve_left hn
    · rintro rfl; exact ⟨ne.symm,Or.inr rfl⟩
  rw [mark,ite_eq_left (mem_insert_self ..),he]
  simp [seen]

theorem mark_age (h : History) (i : ℕ) :
    (mark h i = .fresh ↔ visits h i = 0) ∧
    (once (mark h i) = true ↔ visits h i = 1) ∧
    (mark h i = .old ↔ 2 ≤ visits h i) := by
  induction h with
  | nil => simp [mark,visits,once]
  | cons U h ih =>
    by_cases hi : i ∈ U
    · rw [mark,visits,ite_eq_left hi,ite_eq_left hi]
      cases ht : mark h i <;>
        cases seen (U.erase i) (mark h) <;>
        simp [ht,once,advance] at ih ⊢ <;> omega
    · rwa [mark_out h hi,visits,ite_eq_right hi]

theorem can_wait (h : History) (i : ℕ) (ha : visits h i + 1 < cap p) :
    finalTurn p (mark h i) = false := by
  have he := mark_age h i
  cases p <;> cases hx : mark h i <;>
    simp [hx,finalTurn,once,cap] at ha he ⊢ <;> omega

theorem chance_nonneg (p : Mode) (x y : Tag) : 0 ≤ chance p x y := by
  unfold chance
  split_ifs <;> norm_num

theorem complement (p : Mode) (x y : Tag) : chance p x y + chance p y x = 1 := by
  cases p <;> cases x <;> cases y <;> norm_num [chance,finalTurn,once]

theorem weight_nonneg (p : Mode) (x : Tag) : 0 ≤ weight p x := by
  cases p <;> cases x <;> norm_num [weight]

theorem post_bound (p : Mode) (x y : Tag) :
    chance p x y * (weight p x * weight p y) ≤ weight p (advance x (once y)) := by
  cases p <;> cases x <;> cases y <;> norm_num [chance,finalTurn,once,weight,advance]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

def odds (p : Mode) (h : History) (i j : ℕ) : ℝ :=
  chance p (mark h i) (mark h j)

theorem odds_sum (p : Mode) (h : History) (i j : ℕ) :
    odds p h i j + odds p h j i = 1 := complement ..

def Toss (p : Mode) (h : History) (V U B : Block) (c : ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ 1-c ∧ (U ⊆ V → ∀ i j, i ≠ j → U = {i,j} → ∀ f : Block → ℝ,
    c * f (ask V U B true) + (1-c) * f (ask V U B false) =
    odds p h j i * f (prefer i j B) + odds p h i j * f (prefer j i B))

theorem toss_exists (p : Mode) (h : History) (V U B : Block) : ∃ c, Toss p h V U B c := by
  by_cases hh : U ⊆ V ∧ U.card = 2
  · obtain ⟨hv,he⟩ := hh
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp he
    have ht : ∃ c : ℝ, 0 ≤ c ∧ 0 ≤ 1-c ∧ ∀ f : Block → ℝ,
        c * f (ask V {a,b} B true) + (1-c)*f (ask V {a,b} B false) =
        odds p h b a * f (prefer a b B) + odds p h a b * f (prefer b a B) := by
      rcases (ask_fair hv B).2.2 a b ne rfl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have hr : 1 - odds p h b a = odds p h a b := sub_eq_of_eq_add (odds_sum p h a b).symm
        refine ⟨odds p h b a,chance_nonneg ..,by rw [hr]; exact chance_nonneg ..,?_⟩
        intro f
        rw [h₁,h₂,hr]
      · have hr : 1 - odds p h a b = odds p h b a := sub_eq_of_eq_add (odds_sum p h b a).symm
        refine ⟨odds p h a b,chance_nonneg ..,by rw [hr]; exact chance_nonneg ..,?_⟩
        intro f
        rw [h₁,h₂,hr,add_comm]
    obtain ⟨c,hl,hr,hf⟩ := ht
    refine ⟨c,hl,hr,?_⟩
    intro _ i j _ hij f
    have ha : a ∈ ({i,j} : Block) := hij ▸ mem_insert_self ..
    have hb : b ∈ ({i,j} : Block) := hij ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ne rfl).elim
    · exact hf f
    · exact (hf f).trans (add_comm ..)
    · exact (ne rfl).elim
  refine ⟨0,le_rfl,by norm_num,?_⟩
  exact fun hv i j ne he => (hh ⟨hv,card_eq_two.mpr ⟨i,j,ne,he⟩⟩).elim

def coin (p : Mode) (h : History) (V U B : Block) : ℝ := (toss_exists p h V U B).choose

theorem toss (p : Mode) (h : History) (V U B : Block) : Toss p h V U B (coin p h V U B) :=
  (toss_exists p h V U B).choose_spec

def kernel (p : Mode) (h : History) (V U B C : Block) : ℝ :=
  (if C = ask V U B true then coin p h V U B else 0) +
  (if C = ask V U B false then 1 - coin p h V U B else 0)

theorem kernel_nonneg (p : Mode) (h : History) (V U B C : Block) :
    0 ≤ kernel p h V U B C := by
  obtain ⟨ha,hb,_⟩ := toss p h V U B
  unfold kernel
  apply add_nonneg <;> split <;> first | assumption | exact le_rfl

theorem kernel_allowed {p : Mode} {h : History} {V U B C : Block}
    (hp : 0 < kernel p h V U B C) : Allowed U B C := by
  by_cases he : C = ask V U B true
  · rw [he]; exact ask_legal ..
  by_cases hf : C = ask V U B false
  · rw [hf]; exact ask_legal ..
  simp [kernel,he,hf] at hp

theorem kernel_sum (p : Mode) (h : History) {V B : Block} (U : Block)
    (hb : B ∈ V.powerset) (f : Block → ℝ) :
    ∑ C ∈ V.powerset, kernel p h V U B C * f C =
      coin p h V U B * f (ask V U B true) + (1-coin p h V U B) * f (ask V U B false) := by
  simp only [kernel,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    ite_eq_left (ask_inside U hb true),ite_eq_left (ask_inside U hb false)]

theorem kernel_total (p : Mode) (h : History) {V B : Block} (U : Block)
    (hb : B ∈ V.powerset) : ∑ C ∈ V.powerset, kernel p h V U B C = 1 := by
  simpa using kernel_sum p h U hb (fun _ => 1)

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

def law (p : Mode) (V : Block) : History → Block → ℝ
  | [], B => if B = ∅ then 1 else 0
  | U :: h, C => ∑ B ∈ V.powerset, law p V h B * kernel p h V U B C

theorem law_nonneg (p : Mode) (V : Block) (h : History) (C : Block) : 0 ≤ law p V h C := by
  induction h generalizing C with
  | nil => simp [law]; split <;> norm_num
  | cons U h ih =>
    rw [law]
    exact sum_nonneg fun B _ => mul_nonneg (ih B) (kernel_nonneg ..)

theorem law_total (p : Mode) (V : Block) (h : History) : ∑ B ∈ V.powerset, law p V h B = 1 := by
  induction h with
  | nil => simp [law]
  | cons U h ih =>
    simp only [law]
    rw [sum_comm]
    refine Eq.trans ?_ ih
    apply sum_congr rfl
    intro B hb
    rw [← mul_sum,kernel_total p h U hb,mul_one]

def policy (p : Mode) (V : Block) : RandomPolicy V where
  state := law p V
  move := fun h U B C => law p V h B * kernel p h V U B C
  initial := fun _ _ => rfl
  nonneg := fun h B _ => law_nonneg p V h B
  total := law_total p V
  joint := fun h _ B _ _ _ => mul_nonneg (law_nonneg p V h B) (kernel_nonneg ..)
  row := by
    intro h U B hb
    rw [← mul_sum,kernel_total p h U hb,mul_one]
  col := fun _ _ _ _ => rfl
  valid := by
    intro h U B C _ _ hp
    apply kernel_allowed (p:=p) (h:=h) (V:=V)
    exact pos_of_mul_pos_right hp (law_nonneg p V h B)

theorem policy_avg (p : Mode) (V U : Block) (h : History) (f : Block → ℝ) :
    (policy p V).avg (U :: h) f =
      (policy p V).avg h (fun B =>
        coin p h V U B * f (ask V U B true) + (1-coin p h V U B) * f (ask V U B false)) := by
  change ∑ C ∈ V.powerset, law p V (U :: h) C * f C = _
  simp only [law,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro B hb
  rw [← mul_sum,kernel_sum p h U hb f]
  rfl

variable {V S : Block} {i j : ℕ}

theorem alone (p : Mode) (h : History) (hv : i ∈ V) (hi : i ∈ S) :
    vac (policy p V) ({i} :: h) S = 0 := by
  rw [vac,policy_avg]
  apply sum_eq_zero
  intro B _
  have hh := (ask_fair (singleton_subset_iff.mpr hv) B).2.1 i rfl
  simp [hh,clearSet,disjoint_insert_right,hi]

private theorem leaves_free (hi : i ∈ S) (B : Block) (a b : ℝ) :
    a * clearSet S (prefer i j B) + b * clearSet S (prefer j i B) =
      if j ∈ S then 0 else b * clearSet (insert j S) B := by
  by_cases hb : i ∈ B
  · have hd : ¬ Disjoint S B := fun he => disjoint_left.mp he hi hb
    by_cases hj : j ∈ B <;> simp [prefer,hb,hj,clearSet,disjoint_insert_right,
      disjoint_insert_left,hd]
  · by_cases hj : j ∈ B <;> by_cases hs : j ∈ S <;>
      simp [prefer,hb,hj,clearSet,disjoint_insert_right,disjoint_insert_left,hi,hs]

theorem pair (p : Mode) (h : History) (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) (hi : i ∈ S) :
    vac (policy p V) ({i,j} :: h) S =
      if j ∈ S then 0 else odds p h i j * vac (policy p V) h (insert j S) := by
  rw [vac,policy_avg]
  have he (B : Block) :
      coin p h V {i,j} B * clearSet S (ask V {i,j} B true) +
        (1-coin p h V {i,j} B) * clearSet S (ask V {i,j} B false) =
        if j ∈ S then 0 else odds p h i j * clearSet (insert j S) B := by
    rw [(toss p h V {i,j} B).2.2 hs i j ne rfl,leaves_free hi]
  by_cases hj : j ∈ S
  · simp [RandomPolicy.avg,he,hj]
  · simp only [vac,RandomPolicy.avg,he,ite_eq_right hj,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def openProb (p : Mode) (V : Block) (h : History) (i : ℕ) : ℝ :=
  vac (policy p V) h {i}

theorem left_free (p : Mode) (h : History) (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) :
    openProb p V ({i,j} :: h) i = odds p h i j * vac (policy p V) h {i,j} := by
  rw [openProb,pair p h hs ne (mem_singleton_self _),ite_eq_right (by simp [ne.symm]),pair_comm j]

theorem right_free (p : Mode) (h : History) (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) :
    openProb p V ({i,j} :: h) j = odds p h j i * vac (policy p V) h {i,j} := by
  rw [pair_comm i]
  exact left_free p h (by rwa [pair_comm j]) ne.symm

end
end DegreeGap.Joint
