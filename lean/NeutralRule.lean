import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Fin.Basic

/-! A nine-seat committee problem on a grid of voter pairs. -/

namespace NeutralGrid

noncomputable section

abbrev Ix := Fin 3
abbrev Cell := Ix × Ix
abbrev Block := Cell × Ix
abbrev Voter := Block × Bool
abbrev Triple := {s : Finset Block // s.card = 3}
abbrev Cand := (Ix ⊕ Ix) ⊕ ((Cell × Ix) ⊕ Triple)
noncomputable instance : DecidableEq Cand := Classical.typeDecidableEq Cand
abbrev Committee := Finset Cand
abbrev Profile := Voter → ℕ → Committee

def row (i : Ix) : Cand := .inl (.inl i)
def col (j : Ix) : Cand := .inl (.inr j)
def localName (s : Cell) (l : Ix) : Cand := .inr (.inl (s,l))
def groupName (a : Triple) : Cand := .inr (.inr a)

/-- An upper bound on each candidate's support at the last designated rank. -/
def area : Cand → Finset Block
  | .inl (.inl i) => Finset.univ.image (fun j => ((i, j), 0))
  | .inl (.inr j) => Finset.univ.image (fun i => ((i, j), 0))
  | .inr (.inl (s,_)) => Finset.univ.image (fun l => (s, l))
  | .inr (.inr a) => a.val

structure Good (W : Committee) : Prop where
  size : W.card = 9
  rows : ∀ i, row i ∉ W → ∃ j, col j ∈ W
  cols : ∀ j, col j ∉ W → ∃ i, row i ∈ W
  cells : ∀ i j, row i ∉ W → col j ∉ W → ∃ l, localName (i,j) l ∈ W
  covered : 25 ≤ (W.biUnion area).card

def Adj (W Z : Committee) : Prop := (W \ Z).card = 1 ∧ (Z \ W).card = 1

def exchange (i : Ix) : Ix := i + 1

def twist (s : Cell) : Cell := (s.2, exchange s.1)

def stepBlock (b : Block) : Block := (twist b.1, b.2)

def stepVoter (v : Voter) : Voter := (stepBlock v.1, !v.2)

def blockPerm : Equiv.Perm Block where
  toFun := stepBlock
  invFun b := ((b.1.2 - 1, b.1.1), b.2)
  left_inv := by rintro ⟨⟨i,j⟩,l⟩; simp [stepBlock, twist, exchange]
  right_inv := by rintro ⟨⟨i,j⟩,l⟩; simp [stepBlock, twist, exchange]

def stepTriple (s : Triple) : Triple :=
  ⟨s.val.map blockPerm.toEmbedding, by rw [Finset.card_map, s.property]⟩

def stepName : Cand → Cand
  | .inl (.inl i) => col (exchange i)
  | .inl (.inr j) => row j
  | .inr (.inl (s,l)) => localName (twist s) l
  | .inr (.inr a) => groupName (stepTriple a)

/-- The prefix sets of a strict total ranking, extended constantly past its last rank. -/
def Strict (A : Profile) : Prop :=
  (∀ v, Monotone (A v)) ∧ ∀ v r, (A v r).card = min r (Fintype.card Cand)

def SymmetricProfile (A : Profile) : Prop :=
  ∀ v r c, stepName c ∈ A (stepVoter v) r ↔ c ∈ A v r

def firstTwo (s : Cell) : Committee := {row s.1, col s.2}

def firstThree (u : Block) : Committee :=
  if u.2 = 0 then insert (localName u.1 0) (firstTwo u.1)
  else Finset.univ.image (localName u.1)

def front (u : Block) : Committee :=
  firstThree u ∪ (Finset.univ.filter fun a : Triple => u ∈ a.val).image groupName

structure Prescribed (A : Profile) : Prop where
  second : ∀ i j e, A (((i,j),0),e) 2 = firstTwo (i,j)
  third : ∀ u e, A (u,e) 3 = firstThree u
  last : ∃ R : ℕ, ∀ u e, A (u,e) R = front u

/-- No quota of jointly unrepresented voters at any common cutoff supports a candidate. -/
def JR (A : Profile) (W : Committee) : Prop :=
  ∀ (r : ℕ) (c : Cand) (S : Finset Voter), S.card ≥ 6 →
    (∀ v ∈ S, c ∈ A v r) → ∃ v ∈ S, ∃ d ∈ W, d ∈ A v r

end
end NeutralGrid

namespace NeutralGrid

private theorem two_card (s : Cell) : (firstTwo s).card = 2 := by
  exact Finset.card_pair (by simp [row, col] : row s.1 ≠ col s.2)

private theorem three_card (u : Block) : (firstThree u).card = 3 := by
  unfold firstThree
  split
  · rw [Finset.card_insert_of_notMem, two_card]
    simp [firstTwo, localName, row, col]
  · have hinj : Function.Injective (localName u.1) := by
      intro i j h
      simpa [localName] using h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem front_card (u : Block) :
    (front u).card = 3 + (Finset.univ.filter fun a : Triple => u ∈ a.val).card := by
  have hd : Disjoint (firstThree u)
      ((Finset.univ.filter fun a : Triple => u ∈ a.val).image groupName) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    unfold firstThree at hc
    split at hc <;> simp [groupName, firstTwo, row, col, localName] at hc
  have hinj : Function.Injective groupName := by
    intro a b h
    simpa [groupName] using h
  rw [front, Finset.card_union_of_disjoint hd, three_card,
    Finset.card_image_of_injective _ hinj]

private theorem uniform_front (u v : Block) : (front u).card = (front v).card := by
  let f : Triple → Triple := fun a =>
    ⟨a.val.map (Equiv.swap u v).toEmbedding, by rw [Finset.card_map, a.property]⟩
  have hf : Function.Involutive f := by
    intro a
    apply Subtype.ext
    apply Finset.ext
    intro b
    simp [f]
  rw [front_card, front_card]
  apply congrArg (3 + ·)
  apply Finset.card_bijective f hf.bijective
  intro a
  simp [f]

private structure Ranked (s : Committee) (p : ℕ → Committee) : Prop where
  mono : Monotone p
  size : ∀ r, (p r).card = min r s.card
  top : p s.card = s

private theorem append_one {s : Committee} {p : ℕ → Committee} (hp : Ranked s p)
    (x : Cand) : ∃ q, Ranked (insert x s) q ∧ ∀ r ≤ s.card, q r = p r := by
  by_cases hx : x ∈ s
  · rw [Finset.insert_eq_of_mem hx]
    exact ⟨p, hp, fun _ _ => rfl⟩
  refine ⟨fun r => if r ≤ s.card then p r else insert x s, ⟨?_, ?_, ?_⟩,
    fun _ hr => ite_eq_left hr⟩
  · intro i j hij
    dsimp only
    by_cases hj : j ≤ s.card
    · rw [ite_eq_left (hij.trans hj), ite_eq_left hj]
      exact hp.mono hij
    rw [ite_eq_right hj]
    split
    next hi =>
      exact ((hp.mono hi).trans hp.top.le).trans (Finset.subset_insert x s)
    · exact le_rfl
  · intro r
    rw [Finset.card_insert_of_notMem hx]
    split
    next hr =>
      rw [hp.size, Nat.min_eq_left hr, Nat.min_eq_left (Nat.le.step hr)]
    next hr =>
      rw [Finset.card_insert_of_notMem hx, Nat.min_eq_right (Nat.lt_of_not_le hr)]
  · rw [Finset.card_insert_of_notMem hx, ite_eq_right (Nat.not_succ_le_self _)]

/-- Add the missing candidates without changing any prefix through the old endpoint. -/
private theorem extend_rank {s t : Committee} {p : ℕ → Committee} (hp : Ranked s p)
    (hst : s ⊆ t) : ∃ q, Ranked t q ∧ ∀ r ≤ s.card, q r = p r := by
  suffices h : ∀ d : Committee, ∃ q, Ranked (d ∪ s) q ∧ ∀ r ≤ s.card, q r = p r by
    simpa only [Finset.sdiff_union_of_subset hst] using h (t \ s)
  intro d
  induction d using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact ⟨p, hp, fun _ _ => rfl⟩
  | @insert x d _ ih =>
    rw [Finset.insert_union]
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨w, hw, hwq⟩ := append_one hq x
    have hs : s.card ≤ (d ∪ s).card := Finset.card_le_card Finset.subset_union_right
    exact ⟨w, hw, fun r hr => (hwq r (hr.trans hs)).trans (he r hr)⟩

private theorem ranked_block (u : Block) :
    ∃ p, Ranked Finset.univ p ∧ (u.2 = 0 → p 2 = firstTwo u.1) ∧
      p 3 = firstThree u ∧ p (front u).card = front u := by
  have pair : ∃ s ⊆ firstThree u, s.card = 2 ∧ (u.2 = 0 → s = firstTwo u.1) := by
    by_cases h : u.2 = 0
    · refine ⟨firstTwo u.1, ?_, two_card _, fun _ => rfl⟩
      rw [firstThree, ite_eq_left h]
      exact Finset.subset_insert _ _
    · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq
        (show 2 ≤ (firstThree u).card by rw [three_card]; decide)
      exact ⟨s, hs, hc, fun h' => (h h').elim⟩
  obtain ⟨s, hs, hc, he⟩ := pair
  have h₀ : Ranked ∅ (fun _ => ∅) := ⟨monotone_const, fun _ => by simp, rfl⟩
  obtain ⟨p, hp, _⟩ := extend_rank h₀ (Finset.empty_subset s)
  obtain ⟨q, hq, hqp⟩ := extend_rank hp hs
  have hsub : firstThree u ⊆ front u := Finset.subset_union_left
  obtain ⟨w, hw, hwq⟩ := extend_rank hq hsub
  obtain ⟨z, hz, hzw⟩ := extend_rank hw (Finset.subset_univ _)
  have h2 : 2 ≤ s.card := hc.ge
  have h3 : 3 ≤ (firstThree u).card := (three_card u).ge
  have h23 : 2 ≤ (firstThree u).card := h2.trans (Finset.card_le_card hs)
  have hR := Finset.card_le_card hsub
  refine ⟨z, hz, fun h => ?_, ?_, ?_⟩
  · rw [hzw _ (h23.trans hR), hwq _ h23, hqp _ h2, ← hc, hp.top, he h]
  · rw [hzw _ (h3.trans hR), hwq _ h3, ← three_card u, hq.top]
  · rw [hzw _ le_rfl, hw.top]

theorem prescribed_profile : ∃ A : Profile, Strict A ∧ Prescribed A := by
  let p (u : Block) := (ranked_block u).choose
  have hp (u : Block) := (ranked_block u).choose_spec
  let b : Block := ((0, 0), 0)
  refine ⟨fun v => p v.1, ⟨fun v => (hp v.1).1.mono, ?_⟩,
    ⟨fun i j _ => (hp ((i,j),0)).2.1 rfl, fun u _ => (hp u).2.2.1, (front b).card, ?_⟩⟩
  · intro v r
    simpa only [Finset.card_univ] using (hp v.1).1.size r
  · intro u e
    rw [uniform_front b u]
    exact (hp u).2.2.2


end NeutralGrid

namespace NeutralGrid

noncomputable section

private def six {α : Type} (f : α → α) (x : α) : α :=
  f (f (f (f (f (f x)))))

private theorem bijective_of_six {α : Type} {f : α → α} (h : ∀ x, six f x = x) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    calc
      x = six f x := (h x).symm
      _ = six f y := congrArg (fun z => f (f (f (f (f z))))) hxy
      _ = y := h y
  · intro y
    exact ⟨f (f (f (f (f y)))), h y⟩

private theorem exchange_three : ∀ i : Ix, exchange (exchange (exchange i)) = i := by
  decide

private theorem block_six (b : Block) : six stepBlock b = b := by
  rcases b with ⟨⟨i,j⟩,l⟩
  simp only [six, stepBlock, twist, exchange_three]

private theorem voter_six (v : Voter) : six stepVoter v = v := by
  rcases v with ⟨b,e⟩
  cases e <;> exact Prod.ext (block_six b) rfl

theorem voter_bijective : Function.Bijective stepVoter :=
  bijective_of_six voter_six

private theorem mem_stepTriple (b : Block) (t : Triple) :
    stepBlock b ∈ (stepTriple t).val ↔ b ∈ t.val := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
    have hab : a = b := blockPerm.injective he
    exact hab ▸ ha
  · intro h
    exact Finset.mem_map.mpr ⟨b, h, rfl⟩

private theorem triple_six (t : Triple) : six stepTriple t = t := by
  apply Subtype.ext
  apply Finset.ext
  intro b
  have h : six stepBlock b ∈ (six stepTriple t).val ↔ b ∈ t.val := by
    simp only [six, mem_stepTriple]
  rw [block_six] at h
  exact h

private theorem name_six (c : Cand) : six stepName c = c := by
  rcases c with (i | j) | (b | t)
  · exact congrArg row (exchange_three i)
  · exact congrArg col (exchange_three j)
  · exact congrArg (fun a : Block => localName a.1 a.2) (block_six b)
  · exact congrArg groupName (triple_six t)

theorem name_bijective : Function.Bijective stepName :=
  bijective_of_six name_six

private theorem image_firstTwo (s : Cell) :
    (firstTwo s).image stepName = firstTwo (twist s) := by
  simp only [firstTwo, Finset.image_insert, Finset.image_singleton]
  apply Finset.ext
  intro c
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

private theorem image_firstThree (u : Block) :
    (firstThree u).image stepName = firstThree (stepBlock u) := by
  unfold firstThree
  by_cases h : u.2 = 0
  · have h' : (stepBlock u).2 = 0 := h
    simp only [ite_eq_left h, ite_eq_left h', Finset.image_insert, image_firstTwo]
    rfl
  · have h' : (stepBlock u).2 ≠ 0 := h
    simp only [ite_eq_right h, ite_eq_right h', Finset.image_image]
    rfl

private def groups (u : Block) : Committee :=
  (Finset.univ.filter fun a : Triple => u ∈ a.val).image groupName

private theorem image_groups (u : Block) :
    (groups u).image stepName = groups (stepBlock u) := by
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_image.mpr ⟨stepTriple t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (mem_stepTriple u t).mpr (Finset.mem_filter.mp ht).2
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a, rfl⟩ := (bijective_of_six triple_six).surjective t
    refine Finset.mem_image.mpr ⟨groupName a, ?_, rfl⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (mem_stepTriple u a).mp (Finset.mem_filter.mp ht).2

private theorem image_front (u : Block) : (front u).image stepName = front (stepBlock u) := by
  change (firstThree u ∪ groups u).image stepName = firstThree (stepBlock u) ∪ groups (stepBlock u)
  rw [Finset.image_union, image_firstThree, image_groups]

private def rotate (A : Profile) : Profile :=
  fun v r => (A (blockPerm.symm v.1, !v.2) r).image stepName

private theorem mem_rotate (A : Profile) (v : Voter) (r : ℕ) (c : Cand) :
    stepName c ∈ rotate A (stepVoter v) r ↔ c ∈ A v r := by
  change stepName c ∈ (A (blockPerm.symm (blockPerm v.1), !(!v.2)) r).image stepName ↔ _
  rw [Equiv.symm_apply_apply, Bool.not_not, Prod.mk.eta]
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp h
    exact name_bijective.injective he ▸ hd
  · intro h
    exact Finset.mem_image.mpr ⟨c, h, rfl⟩

private def turns (A : Profile) : ℕ → Profile
  | 0 => A
  | n+1 => rotate (turns A n)

private theorem turns_six (A : Profile) : turns A 6 = A := by
  funext v r
  apply Finset.ext
  intro c
  have h : six stepName c ∈ turns A 6 (six stepVoter v) r ↔ c ∈ A v r := by
    simp only [six, turns, mem_rotate]
  rw [name_six, voter_six] at h
  exact h

-- Keep the same final cutoff across all rotations, since voters use different rotations.
private structure Valid (A : Profile) (R : ℕ) : Prop where
  strict : Strict A
  second : ∀ i j e, A (((i,j),0),e) 2 = firstTwo (i,j)
  third : ∀ u e, A (u,e) 3 = firstThree u
  last : ∀ u e, A (u,e) R = front u

private theorem valid_rotate {A : Profile} {R : ℕ} (h : Valid A R) : Valid (rotate A) R := by
  constructor
  · constructor
    · intro v r s hrs
      exact Finset.image_mono stepName (h.strict.1 (blockPerm.symm v.1, !v.2) hrs)
    · intro v r
      unfold rotate
      rw [Finset.card_image_of_injective _ name_bijective.injective, h.strict.2]
  · intro i j e
    change (A (((j - 1, i), 0), !e) 2).image stepName = _
    rw [h.second, image_firstTwo]
    simp [twist, exchange]
  · intro u e
    change (A (blockPerm.symm u, !e) 3).image stepName = _
    rw [h.third, image_firstThree]
    exact congrArg firstThree (blockPerm.apply_symm_apply u)
  · intro u e
    change (A (blockPerm.symm u, !e) R).image stepName = _
    rw [h.last, image_front]
    exact congrArg front (blockPerm.apply_symm_apply u)

private theorem valid_turns {A : Profile} {R : ℕ} (h : Valid A R) (n : ℕ) :
    Valid (turns A n) R := by
  induction n with
  | zero => exact h
  | succ n ih => exact valid_rotate ih

-- The coordinate sum fixes the residue modulo three and the bit fixes parity.
private def phaseAt (a : Ix) (e : Bool) : ℕ :=
  match a.val with
  | 0 => if e then 3 else 0
  | 1 => if e then 1 else 4
  | _ => if e then 5 else 2

private def phase (v : Voter) : ℕ := phaseAt (v.1.1.1 + v.1.1.2) v.2

private theorem phase_step (v : Voter) :
    phase (stepVoter v) = phase v + 1 ∨
      (phase (stepVoter v) = 0 ∧ phase v + 1 = 6) := by
  have h : ∀ a : Ix, ∀ e : Bool, phaseAt (a + 1) (!e) = phaseAt a e + 1 ∨
      (phaseAt (a + 1) (!e) = 0 ∧ phaseAt a e + 1 = 6) := by decide
  rcases v with ⟨⟨⟨i,j⟩,l⟩,e⟩
  simp only [phase, stepVoter, stepBlock, twist, exchange, ← add_assoc, add_comm j i]
  exact h (i + j) e

theorem transport {A : Profile} (ha : Strict A) (hp : Prescribed A) :
    ∃ B : Profile, Strict B ∧ Prescribed B ∧ SymmetricProfile B := by
  obtain ⟨R, hR⟩ := hp.last
  have h (v : Voter) : Valid (turns A (phase v)) R :=
    valid_turns ⟨ha, hp.second, hp.third, hR⟩ _
  refine ⟨fun v => turns A (phase v) v, ⟨fun v => (h v).strict.1 v,
    fun v => (h v).strict.2 v⟩, ?_, ?_⟩
  · exact ⟨fun i j e => (h (((i,j),0),e)).second i j e,
      fun u e => (h (u,e)).third u e, R, fun u e => (h (u,e)).last u e⟩
  · intro v r c
    have he : turns A (phase (stepVoter v)) = turns A (phase v + 1) := by
      rcases phase_step v with hs | ⟨hz, hs⟩
      · rw [hs]
      · rw [hz, hs, turns_six]
        rfl
    change stepName c ∈ turns A (phase (stepVoter v)) (stepVoter v) r ↔
      c ∈ turns A (phase v) v r
    rw [he]
    exact mem_rotate (turns A (phase v)) v r c


end
end NeutralGrid

namespace NeutralGrid

/-- Three blocks supply a quota by taking both voters in each block. -/
private theorem represented {A : Profile} {W : Committee} (hj : JR A W)
    (r : ℕ) (c : Cand) (B : Finset Block) (hb : B.card = 3)
    (hc : ∀ u ∈ B, ∀ e, c ∈ A (u, e) r) :
    ∃ u ∈ B, ∃ e, ∃ d ∈ W, d ∈ A (u, e) r := by
  have hs : (B ×ˢ (Finset.univ : Finset Bool)).card ≥ 6 := by
    simp [Finset.card_product, hb]
  obtain ⟨⟨u, e⟩, hu, d, hd, hm⟩ := hj r c _ hs (by
    rintro ⟨b, t⟩ h
    exact hc b (Finset.mem_product.mp h).1 t)
  exact ⟨u, (Finset.mem_product.mp hu).1, e, d, hd, hm⟩

private theorem representedLine {A : Profile} {W : Committee} (hj : JR A W)
    (r : ℕ) (c : Cand) (f : Ix → Block) (hf : Function.Injective f)
    (hc : ∀ k e, c ∈ A (f k, e) r) :
    ∃ k e, ∃ d ∈ W, d ∈ A (f k, e) r := by
  have hb : (Finset.univ.image f).card = 3 := by
    rw [Finset.card_image_of_injective _ hf]
    simp [Ix]
  obtain ⟨u, hu, e, d, hd, hm⟩ := represented hj r c _ hb (by
    intro b h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact hc k)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨k, e, d, hd, hm⟩

private theorem third_cases {u : Block} {d : Cand} (h : d ∈ firstThree u) :
    (∃ k, d = localName u.1 k) ∨ (u.2 = 0 ∧ d ∈ firstTwo u.1) := by
  unfold firstThree at h
  split at h
  · rename_i hz
    rcases Finset.mem_insert.mp h with he | hm
    · exact .inl ⟨0, he⟩
    · exact .inr ⟨hz, hm⟩
  · obtain ⟨k, _, he⟩ := Finset.mem_image.mp h
    exact .inl ⟨k, he.symm⟩

private theorem block_mem_area {u : Block} {d : Cand} (h : d ∈ front u) :
    u ∈ area d := by
  rcases u with ⟨⟨i, j⟩, k⟩
  unfold front at h
  rcases Finset.mem_union.mp h with ht | hg
  · rcases third_cases ht with ⟨l, rfl⟩ | ⟨hz, hm⟩
    · simp [localName, area, Finset.mem_image]
    · change k = 0 at hz
      subst k
      rw [firstTwo, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [row, area, Finset.mem_image]
      · simp [col, area, Finset.mem_image]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp ha).2

private theorem choose_blocks {n : ℕ} {S : Finset Block} (h : n ≤ S.card) :
    ∃ B ⊆ S, B.card = n := by
  induction n generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have he : n ≤ (S.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨B, hB, hb⟩ := ih he
    have hnot : u ∉ B := fun hmem => (Finset.mem_erase.mp (hB hmem)).1 rfl
    refine ⟨insert u B, ?_, ?_⟩
    · intro b hmem
      rcases Finset.mem_insert.mp hmem with rfl | hm
      · exact hu
      · exact (Finset.mem_erase.mp (hB hm)).2
    · simp [hnot, hb]

private theorem covered_of_jr {A : Profile} (ha : Prescribed A) {W : Committee}
    (hj : JR A W) : 25 ≤ (W.biUnion area).card := by
  by_contra h
  have hall : (Finset.univ : Finset Block).card = 27 := by
    simp [Block, Cell, Ix, Fintype.card_prod]
  have hmissing : 3 ≤ (Finset.univ \ W.biUnion area).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hall]
    omega
  obtain ⟨B, hB, hb⟩ := choose_blocks hmissing
  obtain ⟨R, hR⟩ := ha.last
  obtain ⟨u, hu, e, d, hd, hm⟩ := represented hj R (groupName ⟨B, hb⟩) B hb (by
    intro b hmem t
    rw [hR, front]
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨⟨B, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)))
  rw [hR] at hm
  exact (Finset.mem_sdiff.mp (hB hu)).2
    (Finset.mem_biUnion.mpr ⟨d, hd, block_mem_area hm⟩)

theorem good_of_jr {A : Profile} (ha : Prescribed A) {W : Committee}
    (hw : W.card = 9) (hj : JR A W) : Good W := by
  refine ⟨hw, ?_, ?_, ?_, covered_of_jr ha hj⟩
  · intro i hi
    obtain ⟨j, e, d, hd, hm⟩ := representedLine hj 2 (row i) (fun j => ((i, j), 0))
      (by intro a b h; simpa using h) (by
        intro j e
        rw [ha.second]
        simp [firstTwo])
    rw [ha.second, firstTwo, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact (hi hd).elim
    · exact ⟨j, hd⟩
  · intro j hj'
    obtain ⟨i, e, d, hd, hm⟩ := representedLine hj 2 (col j) (fun i => ((i, j), 0))
      (by intro a b h; simpa using h) (by
        intro i e
        rw [ha.second]
        simp [firstTwo])
    rw [ha.second, firstTwo, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨i, hd⟩
    · exact (hj' hd).elim
  · intro i j hi hj'
    obtain ⟨k, e, d, hd, hm⟩ := representedLine hj 3 (localName (i, j) 0)
      (fun k => ((i, j), k)) (by intro a b h; simpa using h) (by
        intro k e
        rw [ha.third, firstThree]
        split
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    rw [ha.third] at hm
    rcases third_cases hm with ⟨l, rfl⟩ | ⟨_, ht⟩
    · exact ⟨l, hd⟩
    · rw [firstTwo, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (hi hd).elim
      · exact (hj' hd).elim

end NeutralGrid

/-! A departing line forces disjoint coverage by the eight retained winners. -/

namespace NeutralGrid

open Finset

noncomputable section

def line (b : Bool) (i : Ix) : Cand := if b then col i else row i

private def square (b : Bool) (i j : Ix) : Cell := if b then (j,i) else (i,j)

private theorem line_inj (b : Bool) : Function.Injective (line b) := by
  intro i j h
  cases b <;> simpa [line, row, col] using h

private theorem line_ne (b : Bool) (i j : Ix) : line b i ≠ line (!b) j := by
  cases b <;> simp [line, row, col]

private theorem area_line (b : Bool) (i : Ix) :
    area (line b i) = univ.image (fun j => (square b i j, (0 : Ix))) := by
  cases b <;> rfl

private theorem meet_line (b : Bool) (i j : Ix) :
    (square b i j, (0 : Ix)) ∈ area (line b i) := by
  rw [area_line]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

private theorem meet_other (b : Bool) (i j : Ix) :
    (square b i j, (0 : Ix)) ∈ area (line (!b) j) := by
  rw [area_line]
  exact mem_image.mpr ⟨i, mem_univ _, by cases b <;> rfl⟩

private theorem cover_le (U : Committee) : (U.biUnion area).card ≤ 3 * U.card := by
  have ha (d : Cand) : (area d).card ≤ 3 := by
    have img (f : Ix → Block) : (univ.image f).card ≤ 3 := by
      simpa [Ix] using (card_image_le (s := (univ : Finset Ix)) (f := f))
    rcases d with (i|j) | (⟨s,l⟩|t)
    · exact img (fun j => ((i,j),0))
    · exact img (fun i => ((i,j),0))
    · exact img (fun l => (s,l))
    · exact t.property.le
  induction U using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    rw [biUnion_insert, card_insert_of_notMem hd]
    have := card_union_le (area d) (S.biUnion area)
    have := ha d
    omega

private theorem on_erase {W : Committee} {d : Cand} (hd : d ∈ W) :
    W.biUnion area = area d ∪ (W.erase d).biUnion area := by
  simpa only [insert_erase hd] using
    (biUnion_insert (s := W.erase d) (a := d) (t := area))

private theorem private_block {W : Committee} (g : Good W) {d : Cand} (hd : d ∈ W) :
    ∃ u ∈ area d, u ∉ (W.erase d).biUnion area := by
  by_contra! h
  have hs : area d ⊆ (W.erase d).biUnion area := fun u hu => h u hu
  have hw := g.covered
  rw [on_erase hd, union_eq_right.mpr hs] at hw
  have hl := cover_le (W.erase d)
  rw [card_erase_of_mem hd, g.size] at hl
  omega

private theorem full_disjoint {U : Committee} (h : 3 * U.card ≤ (U.biUnion area).card)
    {d e : Cand} (hd : d ∈ U) (he : e ∈ U) (hne : e ≠ d)
    (u : Block) (hud : u ∈ area d) (hue : u ∈ area e) : False := by
  have hu : u ∈ area d ∩ (U.erase d).biUnion area :=
    mem_inter.mpr ⟨hud,mem_biUnion.mpr ⟨e,mem_erase.mpr ⟨hne,he⟩,hue⟩⟩
  have hpos := Finset.card_pos.mpr ⟨u, hu⟩
  have hsmall := cover_le {d}
  simp only [singleton_biUnion,card_singleton] at hsmall
  have hrest := cover_le (U.erase d)
  have hcard := card_erase_add_one hd
  have hboth := card_union_add_card_inter (area d) ((U.erase d).biUnion area)
  rw [on_erase hd] at h
  omega

private theorem other_exists {W : Committee} (g : Good W) (b : Bool) (i : Ix)
    (hi : line b i ∉ W) : ∃ j, line (!b) j ∈ W := by
  cases b
  · exact g.rows i hi
  · exact g.cols i hi

private def rescues (b : Bool) (i j : Ix) (d : Cand) : Prop :=
  d = line (!b) j ∨ ∃ l, d = localName (square b i j) l

private theorem rescue {W : Committee} (g : Good W) (b : Bool) (i : Ix)
    (hi : line b i ∉ W) (j : Ix) : ∃ d ∈ W, rescues b i j d := by
  by_cases h : line (!b) j ∈ W
  · exact ⟨_,h,Or.inl rfl⟩
  cases b
  · obtain ⟨l,hl⟩ := g.cells i j hi h
    exact ⟨_,hl,Or.inr ⟨l,rfl⟩⟩
  · obtain ⟨l,hl⟩ := g.cells j i h hi
    exact ⟨_,hl,Or.inr ⟨l,rfl⟩⟩

private theorem rescued (b : Bool) (i j : Ix) {d : Cand} (h : rescues b i j d) :
    (square b i j, (0 : Ix)) ∈ area d ∧ ∀ k, line b k ≠ d := by
  rcases h with rfl | ⟨l,rfl⟩
  · exact ⟨meet_other b i j, fun k => line_ne b k j⟩
  · refine ⟨mem_image.mpr ⟨0,mem_univ _,rfl⟩, ?_⟩
    intro k
    cases b <;> simp [line, row, col, localName]

private theorem rescue_unique {b : Bool} {i j k : Ix} {d : Cand}
    (h : rescues b i j d) (h' : rescues b i k d) : j = k := by
  rcases h with rfl | ⟨x,rfl⟩ <;> rcases h' with he | ⟨y,he⟩
  · exact line_inj (!b) he
  · cases b <;> simp [line, row, col,localName] at he
  · cases b <;> simp [line, row, col,localName] at he
  · cases b <;> simp [square,localName] at he <;> exact he.1

/-- Losing a line never inserts a parallel line. The remaining winners cannot
include both a row and a column, since then they would cover fewer than 24 blocks. -/
theorem lost_line {W Z : Committee} (gw : Good W) (gz : Good Z) (a : Adj W Z)
    {b : Bool} {i : Ix} (hi : line b i ∈ W) (hn : line b i ∉ Z) :
    (∀ k, line b k ∈ Z → line b k ∈ W) ∧
    (∀ k, k ≠ i → line b k ∈ W → ∀ j, line (!b) j ∉ W) := by
  obtain ⟨u,hu,huo⟩ := private_block gw hi
  rw [area_line] at hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  obtain ⟨d,hd,hr⟩ := rescue gz b i hn j
  obtain ⟨hdc,hdl⟩ := rescued b i j hr
  have hdo : d ∉ W := fun h => huo (mem_biUnion.mpr
    ⟨d, mem_erase.mpr ⟨(hdl i).symm,h⟩,hdc⟩)
  have same : ∀ e ∈ Z, e ∉ W → e = d := by
    obtain ⟨p,hp⟩ := card_eq_one.mp a.2
    have eq (e) (he : e ∈ Z) (ho : e ∉ W) : e = p := by
      have hx : e ∈ Z \ W := mem_sdiff.mpr ⟨he,ho⟩
      rw [hp] at hx
      exact mem_singleton.mp hx
    exact fun e he ho => (eq e he ho).trans (eq d hd hdo).symm
  refine ⟨fun k hk => Classical.byContradiction fun ho => hdl k (same _ hk ho), ?_⟩
  have hs : W.biUnion area ⊆ insert (square b i j, (0 : Ix))
      ((W.erase (line b i)).biUnion area) := by
    rw [on_erase hi,area_line]
    refine union_subset ?_ (subset_insert _ _)
    intro v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    by_cases ht : t = j
    · subst t; exact mem_insert_self _ _
    obtain ⟨e,he,hre⟩ := rescue gz b i hn t
    obtain ⟨hec,hel⟩ := rescued b i t hre
    have hew : e ∈ W := by
      by_contra ho
      have heq := same _ he ho
      subst e
      exact ht (rescue_unique hre hr)
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨e,mem_erase.mpr ⟨(hel i).symm,hew⟩,hec⟩)
  have hb := (gw.covered.trans (card_le_card hs)).trans (card_insert_le _ _)
  have hf : 3 * (W.erase (line b i)).card ≤ ((W.erase (line b i)).biUnion area).card := by
    rw [card_erase_of_mem hi,gw.size]
    omega
  intro k hki hk t hcol
  exact full_disjoint hf (mem_erase.mpr ⟨fun h => hki (line_inj b h),hk⟩)
    (mem_erase.mpr ⟨(line_ne b i t).symm,hcol⟩) (line_ne b k t).symm
    _ (meet_line b k t) (meet_other b k t)


/-- Paths use distinct committees differing by exactly one replacement at each step. -/
inductive Walk (P : Committee → Prop) : Committee → Committee → Prop where
  | nil (W : Committee) : Walk P W W
  | cons {W Z U : Committee} : P W → P Z → Adj W Z → Walk P Z U → Walk P W U

private def two (b : Bool) (W : Committee) : Prop :=
  ∃ i j, i ≠ j ∧ line b i ∈ W ∧ line b j ∈ W

private theorem pair_off (i : Ix) : ∃ j k : Ix, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  revert i
  decide

private theorem partner {b : Bool} {W : Committee} (h : two b W) (i : Ix) :
    ∃ j, j ≠ i ∧ line b j ∈ W := by
  obtain ⟨s,t,hst,hs,ht⟩ := h
  by_cases hsi : s = i
  · exact ⟨t, fun h => hst (hsi.trans h.symm),ht⟩
  · exact ⟨s,hsi,hs⟩

private theorem two_step {W Z : Committee} (gw : Good W) (gz : Good Z) (a : Adj W Z)
    (b : Bool) (h : two b W) : two b Z := by
  by_cases hall : ∀ i, line b i ∈ W → line b i ∈ Z
  · obtain ⟨i,j,hij,hi,hj⟩ := h
    exact ⟨i,j,hij,hall i hi,hall j hj⟩
  simp only [not_forall] at hall
  obtain ⟨i,hi,hiz⟩ := hall
  obtain ⟨q,hqi,hq⟩ := partner h i
  have nother := (lost_line gw gz a hi hiz).2 q hqi hq
  have keep (p : Ix) (hp : p ≠ i) : line b p ∈ Z := by
    have hwp : line b p ∈ W := by
      by_contra ho
      obtain ⟨j,hj⟩ := other_exists gw b p ho
      exact nother j hj
    by_contra hz
    obtain ⟨d,hd⟩ := card_eq_one.mp a.1
    have h1 : line b i ∈ W \ Z := mem_sdiff.mpr ⟨hi,hiz⟩
    have h2 : line b p ∈ W \ Z := mem_sdiff.mpr ⟨hwp,hz⟩
    rw [hd,mem_singleton] at h1 h2
    exact hp (line_inj b (h2.trans h1.symm))
  obtain ⟨j,k,hjk,hj,hk⟩ := pair_off i
  exact ⟨j,k,hjk,keep j hj,keep k hk⟩

private theorem two_adj {W Z : Committee} (gw : Good W) (gz : Good Z) (a : Adj W Z)
    (b : Bool) : two b W ↔ two b Z :=
  ⟨two_step gw gz a b, two_step gz gw ⟨a.2,a.1⟩ b⟩

private theorem two_walk {P : Committee → Prop} (h : ∀ W, P W → Good W)
    {W Z : Committee} (p : Walk P W Z) (b : Bool) : two b W ↔ two b Z := by
  induction p with
  | nil => exact Iff.rfl
  | cons hw hz a _ ih => exact (two_adj (h _ hw) (h _ hz) a b).trans ih

/-- When the two orientations agree on whether two lines are present, no line
can leave. With at least two of each kind an intersection would remain. With
fewer, losing the sole line of one kind would force all three of the other. -/
private theorem rigid_step {W Z : Committee} (gw : Good W) (gz : Good Z) (a : Adj W Z)
    (b : Bool) (bal : two b W ↔ two (!b) W) (i : Ix) (hi : line b i ∈ W) :
    line b i ∈ Z := by
  by_contra ho
  obtain ⟨only,other⟩ := lost_line gw gz a hi ho
  by_cases ht : two b W
  · obtain ⟨j,hj,hjw⟩ := partner ht i
    obtain ⟨k,_,_,hk,_⟩ := bal.mp ht
    exact other j hj hjw k hk
  have absent (j) : line b j ∉ Z := by
    intro hj
    by_cases he : j = i
    · subst j; exact ho hj
    exact ht ⟨j,i,he,only j hj,hi⟩
  have all_other (j) : line (!b) j ∈ Z := by
    by_contra hu
    obtain ⟨t,htz⟩ := other_exists gz (!b) j hu
    rw [Bool.not_not] at htz
    exact absent t htz
  exact ht (bal.mpr ((two_adj gw gz a (!b)).mpr
    ⟨0,1,by decide,all_other 0,all_other 1⟩))

private theorem rigid_walk {P : Committee → Prop} (h : ∀ W, P W → Good W)
    {W Z : Committee} (p : Walk P W Z) (b : Bool) (i : Ix)
    (bal : two b W ↔ two (!b) W) : line b i ∈ W ↔ line b i ∈ Z := by
  induction p with
  | nil => exact Iff.rfl
  | cons hw hz a _ ih =>
    have gw := h _ hw
    have gz := h _ hz
    have bz := (two_adj gw gz a b).symm.trans (bal.trans (two_adj gw gz a (!b)))
    exact Iff.trans ⟨rigid_step gw gz a b bal i,
      rigid_step gz gw ⟨a.2,a.1⟩ b bz i⟩ (ih bz)

private theorem all_three (p : Ix → Prop) (h : ∀ i, p i ↔ p (exchange i))
    (i : Ix) (hi : p i) (j : Ix) : p j := by
  have possibilities : ∀ a b : Ix, b = a ∨ b = exchange a ∨ b = exchange (exchange a) := by
    decide
  rcases possibilities i j with rfl | rfl | rfl
  · exact hi
  · exact (h i).mp hi
  · exact (h _).mp ((h i).mp hi)

/-- Every walk to the twisted image would keep every line fixed. The twist
has one orbit on lines, and neither all six nor none of them is possible. -/
theorem separated {P : Committee → Prop} (h : ∀ W, P W → Good W)
    {W Z : Committee} (gw : Good W) (image : ∀ c, stepName c ∈ Z ↔ c ∈ W) :
    ¬ Walk P W Z := by
  intro p
  have swapped (i : Ix) : row i ∈ Z ↔ col i ∈ W := image (col i)
  have hv : two false Z ↔ two true W := by
    change (∃ i j, i ≠ j ∧ row i ∈ Z ∧ row j ∈ Z) ↔
      ∃ i j, i ≠ j ∧ col i ∈ W ∧ col j ∈ W
    simp only [swapped]
  have bal := (two_walk h p false).trans hv
  have rr (i : Ix) : row i ∈ W ↔ row i ∈ Z := rigid_walk h p false i bal
  have cc (i : Ix) : col i ∈ W ↔ col i ∈ Z := rigid_walk h p true i bal.symm
  have rc (i : Ix) : row i ∈ W ↔ col i ∈ W := (rr i).trans (swapped i)
  have cyc (i : Ix) : row i ∈ W ↔ row (exchange i) ∈ W :=
    (image (row i)).symm.trans ((cc (exchange i)).symm.trans (rc (exchange i)).symm)
  have exists_row : ∃ i, row i ∈ W := by
    by_cases hc : col 0 ∈ W
    · exact ⟨0,(rc 0).mpr hc⟩
    · exact gw.cols 0 hc
  obtain ⟨i,hi⟩ := exists_row
  have every := all_three (fun j => row j ∈ W) cyc i hi
  obtain ⟨u,hu,honly⟩ := private_block gw hi
  change u ∈ area (line false i) at hu
  rw [area_line] at hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact honly (mem_biUnion.mpr ⟨col j,mem_erase.mpr
    ⟨(line_ne false i j).symm,(rc j).mp (every j)⟩,meet_other false i j⟩)

end
end NeutralGrid

/-! No anonymous neutral rule can keep its outputs in one rank-JR component. -/

namespace NeutralGrid

open Finset

noncomputable section

/-- The quota is six voters for a committee of nine. -/
theorem electorate : Fintype.card Voter = 9 * 6 := by
  simp [Voter, Block, Cell, Ix, Fintype.card_prod]

def RankPJRPlus (A : Profile) (W : Committee) : Prop :=
  ∀ (r l : ℕ) (c : Cand) (S : Finset Voter), 0 < l → l ≤ 9 →
    l * Fintype.card Voter ≤ 9 * S.card → c ∉ W → (∀ v ∈ S, c ∈ A v r) →
    l ≤ (W ∩ S.biUnion (fun v => A v r)).card

theorem jr_of_plus {A : Profile} {W : Committee} (hp : RankPJRPlus A W) : JR A W := by
  intro r c S large approve
  by_cases h : c ∈ W
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨v,hv,c,h,approve v hv⟩
  have ht := hp r 1 c S (by decide) (by decide) (by rw [electorate]; omega) h approve
  obtain ⟨d,hd⟩ := Finset.card_pos.mp ht
  obtain ⟨hdw,hdv⟩ := mem_inter.mp hd
  obtain ⟨v,hv,hd'⟩ := mem_biUnion.mp hdv
  exact ⟨v,hv,d,hdw,hd'⟩

/-- A correspondence on strict profiles at this electorate and house size. -/
abbrev Rule := Profile → Committee → Prop

def Total (f : Rule) : Prop := ∀ A, Strict A → ∃ W, f A W

def Anonymous (f : Rule) : Prop :=
  ∀ A B, Strict A → Strict B → ∀ σ : Voter → Voter, Function.Bijective σ →
    (∀ v r, B (σ v) r = A v r) → ∀ W, f A W → f B W

def Neutral (f : Rule) : Prop :=
  ∀ A B, Strict A → Strict B → ∀ π : Cand → Cand, Function.Bijective π →
    (∀ v r c, π c ∈ B v r ↔ c ∈ A v r) → ∀ W, f A W → f B (W.image π)

/-- The intermediate committees need only satisfy the given condition. They need
not themselves be selected by the rule. -/
def ConnectedIn (f : Rule) (P : Profile → Committee → Prop) : Prop :=
  ∀ A, Strict A →
    (∀ W, f A W → W.card = 9 ∧ P A W) ∧
    (∀ W Z, f A W → f A Z → Walk (fun U => U.card = 9 ∧ P A U) W Z)

theorem image_selected {f : Rule} (han : Anonymous f) (hne : Neutral f)
    {A : Profile} (hs : Strict A) (ha : SymmetricProfile A)
    {W : Committee} (hw : f A W) : f A (W.image stepName) := by
  let B : Profile := fun v => A (stepVoter v)
  have hb : Strict B := ⟨fun v => hs.1 (stepVoter v), fun v => hs.2 (stepVoter v)⟩
  have hm := hne A B hs hb stepName name_bijective ha W hw
  exact han B A hb hs stepVoter voter_bijective (fun _ _ => rfl) _ hm

/-- A single strict profile separates each rank-JR committee from its image
under the same candidate and voter permutations. -/
theorem symmetric_obstruction :
    ∃ A : Profile, Strict A ∧ SymmetricProfile A ∧
      ∀ W : Committee, W.card = 9 → JR A W →
        ¬ Walk (fun U => U.card = 9 ∧ JR A U) W (W.image stepName) := by
  obtain ⟨B,hb,hp⟩ := prescribed_profile
  obtain ⟨A,hs,hr,ha⟩ := transport hb hp
  refine ⟨A,hs,ha,?_⟩
  intro W hw hj
  refine separated (fun _ h => good_of_jr hr h.1 h.2) (good_of_jr hr hw hj) ?_
  intro c
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    exact (name_bijective.1 he) ▸ hd
  · exact fun h => mem_image_of_mem stepName h

theorem no_connected_jr :
    ¬ ∃ f : Rule, Total f ∧ Anonymous f ∧ Neutral f ∧ ConnectedIn f JR := by
  rintro ⟨f,ht,han,hne,hc⟩
  obtain ⟨A,hs,ha,bad⟩ := symmetric_obstruction
  obtain ⟨W,hw⟩ := ht A hs
  obtain ⟨legal,path⟩ := hc A hs
  obtain ⟨size,jr⟩ := legal W hw
  exact bad W size jr (path _ _ hw (image_selected han hne hs ha hw))

private theorem weaken {A : Profile} {W Z : Committee}
    (p : Walk (fun U => U.card = 9 ∧ RankPJRPlus A U) W Z) :
    Walk (fun U => U.card = 9 ∧ JR A U) W Z := by
  induction p with
  | nil => exact .nil _
  | cons hw hz a _ ih =>
    exact .cons ⟨hw.1,jr_of_plus hw.2⟩ ⟨hz.1,jr_of_plus hz.2⟩ a ih

/-- The negative answer for rank-PJR+. -/
theorem no_connected_plus :
    ¬ ∃ f : Rule, Total f ∧ Anonymous f ∧ Neutral f ∧ ConnectedIn f RankPJRPlus := by
  rintro ⟨f,ht,han,hne,hc⟩
  refine no_connected_jr ⟨f,ht,han,hne,?_⟩
  intro A hs
  obtain ⟨legal,path⟩ := hc A hs
  exact ⟨fun W hw => ⟨(legal W hw).1,jr_of_plus (legal W hw).2⟩,
    fun W Z hw hz => weaken (path W Z hw hz)⟩

end
end NeutralGrid

#print axioms NeutralGrid.Ix
#print axioms NeutralGrid.Cell
#print axioms NeutralGrid.Block
#print axioms NeutralGrid.Voter
#print axioms NeutralGrid.Triple
#print axioms NeutralGrid.Cand
#print axioms NeutralGrid.Committee
#print axioms NeutralGrid.Profile
#print axioms NeutralGrid.row
#print axioms NeutralGrid.col
#print axioms NeutralGrid.localName
#print axioms NeutralGrid.groupName
#print axioms NeutralGrid.area
#print axioms NeutralGrid.Good
#print axioms NeutralGrid.Adj
#print axioms NeutralGrid.exchange
#print axioms NeutralGrid.twist
#print axioms NeutralGrid.stepBlock
#print axioms NeutralGrid.stepVoter
#print axioms NeutralGrid.blockPerm
#print axioms NeutralGrid.stepTriple
#print axioms NeutralGrid.stepName
#print axioms NeutralGrid.Strict
#print axioms NeutralGrid.SymmetricProfile
#print axioms NeutralGrid.firstTwo
#print axioms NeutralGrid.firstThree
#print axioms NeutralGrid.front
#print axioms NeutralGrid.Prescribed
#print axioms NeutralGrid.JR
#print axioms NeutralGrid.line
#print axioms NeutralGrid.Walk
#print axioms NeutralGrid.RankPJRPlus
#print axioms NeutralGrid.Rule
#print axioms NeutralGrid.Total
#print axioms NeutralGrid.Anonymous
#print axioms NeutralGrid.Neutral
#print axioms NeutralGrid.ConnectedIn
