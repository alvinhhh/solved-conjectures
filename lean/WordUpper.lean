import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WordsUpper
open Finset
variable {α β : Type}

def Match (w : ℕ → α) (s p m : ℕ) : Prop :=
  ∀ i < m, w (s + i) = w (s + p + i)

def Image (h : α → List β) (w : ℕ → α) (v : ℕ → β) : Prop :=
  ∀ n, ∀ i, ((List.range n).map w |>.flatMap h)[i]? ≠ none →
    ((List.range n).map w |>.flatMap h)[i]? = some (v i)

def Upper (w : ℕ → α) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ k : ℕ, 0 < k → ∃ N, ∀ s p m, 0 < p → N ≤ p+m →
    Match w s p m → b*k*(p+m) ≤ (a*k+b)*p

def Below (w : ℕ → α) (c : ℕ) : Prop :=
  ∃ N, ∀ s p m, 0 < p → N ≤ p+m → Match w s p m → p+m < c*p

def block (w : ℕ → α) (s n : ℕ) := (List.range n).map (fun i => w (s+i))

@[simp] theorem blen (w : ℕ → α) (s n : ℕ) : (block w s n).length = n := by
  simp [block]

@[simp] theorem bget (w : ℕ → α) (s n i : ℕ) (hi : i < (block w s n).length) :
    (block w s n)[i] = w (s+i) := by simp [block]

theorem beq {w : ℕ → α} {s t n : ℕ} :
    block w s n = block w t n ↔ ∀ i < n, w (s+i) = w (t+i) := by
  constructor
  · intro h i hi
    have e := congrArg (fun l : List α => l[i]?) h
    simpa [List.getElem?_eq_getElem (show i < (block w s n).length by simpa),
      List.getElem?_eq_getElem (show i < (block w t n).length by simpa)] using e
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [h i (by simpa using hi)]

theorem split (w : ℕ → α) (s n m : ℕ) :
    block w s (n+m) = block w s n ++ block w (s+n) m := by
  apply List.ext_getElem (by simp)
  intro i hi _
  by_cases h : i < (block w s n).length
  · rw [List.getElem_append_left h]; simp
  · rw [List.getElem_append_right (le_of_not_gt h)]
    simp only [bget, blen]
    simp only [blen] at h
    congr 1; omega

theorem slide {w : ℕ → α} {s t n i j : ℕ} (h : block w s n = block w t n)
    (hij : i+j ≤ n) : block w (s+i) j = block w (t+i) j := by
  apply beq.mpr
  intro a ha
  simpa only [Nat.add_assoc] using beq.mp h (i+a) (by omega)

section Maxima
variable [LinearOrder β] {v : ℕ → β}

theorem shorten {s t n m : ℕ} (h : block v s n ≤ block v t n) (hm : m ≤ n) :
    block v s m ≤ block v t m := by
  by_contra! h'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [split v s, split v t] at h
  apply (not_lt_of_ge h)
  have aux (a b : List β) (he : a.length = b.length) (hlt : a < b) (c e : List β) :
      a ++ c < b ++ e := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons x a ih =>
      cases b with
      | nil => simp at he
      | cons y b =>
        simp only [List.cons_append, List.cons_lt_cons_iff] at hlt ⊢
        exact hlt.imp_right fun ⟨hxy,hab⟩ => ⟨hxy,ih b (by simpa using he) hab⟩
  exact aux _ _ (by simp) h' _ _

theorem cancel {a b c : List β} (h : a ++ b ≤ a ++ c) : b ≤ c := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    apply ih
    by_contra! h'
    exact (not_lt_of_ge h) (List.Lex.cons h')

theorem peak [Finite β] (v : ℕ → β) (H : ℕ) (P : ℕ → ℕ → Prop)
    (ex : ∀ d, ∃ x, P d x) :
    ∃ d, ∀ e, ∃ x, P e x ∧ ∀ y, P d y → block v y H ≤ block v x H := by
  classical
  let choices (d : ℕ) := ((List.finite_length_eq β H).toFinset.filter
    (fun l => ∃ x, P d x ∧ block v x H = l))
  have mem (d x) (h : P d x) : block v x H ∈ choices d := by
    exact mem_filter.mpr ⟨by simp, x, h, rfl⟩
  have ne (d) : (choices d).Nonempty := by
    obtain ⟨x,h⟩ := ex d
    exact ⟨_,mem d x h⟩
  let f (d) := (choices d).max' (ne d)
  have hit (d) : ∃ x, P d x ∧ block v x H = f d :=
    (mem_filter.mp ((choices d).max'_mem (ne d))).2
  have fin : (Set.range f).Finite := by
    apply (List.finite_length_eq β H).subset
    rintro _ ⟨d,rfl⟩
    obtain ⟨x,_,hx⟩ := hit d
    rw [← hx]; exact blen _ _ _
  have hn : fin.toFinset.Nonempty := ⟨f 0, by simp⟩
  obtain ⟨d,hd⟩ := fin.mem_toFinset.mp (fin.toFinset.min'_mem hn)
  refine ⟨d, fun e => ?_⟩
  obtain ⟨x,hx,hxe⟩ := hit e
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [hxe]
  apply le_trans (show block v y H ≤ f d from le_max' _ _ (mem d y hy))
  rw [hd]
  exact min'_le _ _ (by simp)

-- S is the set of eligible positions, T its marked boundaries.
structure Occ (v : ℕ → β) (S T : ℕ → Prop) (u : List β) (a : ℕ) : Prop where
  word : block v a u.length = u
  inside : ∀ i, i ≤ u.length → S (a+i)
  left : T a
  right : T (a+u.length)

variable {S T : ℕ → Prop} {H M L : ℕ} {u : List β} {a b x : ℕ}

def Best (v : ℕ → β) (H : ℕ) (S : ℕ → Prop) (x : ℕ) :=
  ∀ y, S y → block v y H ≤ block v x H

theorem tailMax (oa : Occ v S T u a) (ob : Occ v S T u b)
    (ax : a ≤ x) (xe : x ≤ a+u.length) (hm : u.length+L ≤ H)
    (mx : Best v H S x) :
    block v (b+u.length) L ≤ block v (a+u.length) L := by
  let i := x-a
  let r := u.length-i
  have hi : i ≤ u.length := by unfold i; omega
  have hir : i+r = u.length := by unfold r; omega
  have hax : a+i = x := by unfold i; omega
  have e := slide (i := i) (j := r) (ob.word.trans oa.word.symm) hir.le
  have h := shorten (mx _ (ob.inside i hi)) (show r+L ≤ H by omega)
  rw [← hax, split v (b+i), split v (a+i), e, Nat.add_assoc b i,
    Nat.add_assoc a i, hir] at h
  exact cancel h

theorem tailEq (oa : Occ v S T u a) (ob : Occ v S T u b)
    (ax : a ≤ x) (xe : x ≤ a+u.length) (hm : u.length+L ≤ H)
    (mx : Best v H S x) {y : ℕ} (by' : b ≤ y) (ye : y ≤ b+u.length)
    (my : Best v H S y) :
    block v (a+u.length) L = block v (b+u.length) L :=
  le_antisymm (tailMax ob oa by' ye hm my) (tailMax oa ob ax xe hm mx)

-- Equal continuations of two equal tiles give equal starts as well.
omit [LinearOrder β] in
theorem startEq (oa : Occ v S T u a) (ob : Occ v S T u b)
    (ht : block v (a+u.length) L = block v (b+u.length) L) :
    block v a (u.length+L) = block v b (u.length+L) := by
  rw [split v a, split v b, oa.word, ob.word, ht]

/-- Finite two-maxima lemma. The q copies at x i are all maximal among S.
At y we attain the maximum over the marked positions T. Both incident tiles
and the q covering tiles are available for comparisons. -/
theorem twoMaxima [Fintype α] {q c : ℕ} (h : α → List β)
    (hm : ∀ z, (h z).length ≤ M) (hh : 2*M+L ≤ H)
    (x a : Fin q → ℕ) (f : Fin q → α)
    (cov : ∀ i, Occ v S T (h (f i)) (a i))
    (left : ∀ i, a i ≤ x i) (right : ∀ i, x i < a i+(h (f i)).length)
    (mx : ∀ i, Best v H S (x i))
    (aper : ∀ z p, 0 < p → p ≤ 2*M → ¬ Match v z p L)
    (cap : ∀ I : Finset (Fin q), (∀ i ∈ I, ∀ j ∈ I, x i-a i = x j-a j) → I.card ≤ c)
    (b y : ℕ) (j k : α) (incoming : Occ v S T (h j) b)
    (edge : b+(h j).length = y) (outgoing : Occ v S T (h k) y)
    (my : Best v H T y) :
    q ≤ (Fintype.card α - 1)*c := by
  classical
  have eqW (i l : Fin q) : block v (x i) H = block v (x l) H := by
    have hs (r : Fin q) : S (x r) := by
      have e := (cov r).inside (x r-a r) (by have := right r; omega)
      rwa [Nat.add_sub_of_le (left r)] at e
    exact le_antisymm (mx l _ (hs i)) (mx i _ (hs l))
  have no (i l : Fin q) (d e : ℕ) (hd : d ≤ M) (he : e ≤ M)
      (hlt : d < e) (ht : block v (x i+d) L = block v (x l+e) L) : False := by
    have h' := slide (i := e) (j := L) (eqW l i) (by omega)
    have per := ht.trans h'
    apply aper (x i+d) (e-d) (by omega) (by omega)
    unfold Match
    rw [show x i+d+(e-d) = x i+e by omega]
    exact beq.mp per
  have offsets (i l : Fin q) (hf : f i = f l) : x i-a i = x l-a l := by
    have ol := cov l
    have rl := right l
    rw [← hf] at ol rl
    have li := left i
    have ll := left l
    have ri := right i
    have mi := hm (f i)
    have ht := tailEq (L := L) (cov i) ol li ri.le (by omega) (mx i) ll rl.le (mx l)
    let d := a i+(h (f i)).length-x i
    let e := a l+(h (f i)).length-x l
    have hd : d ≤ M := by unfold d; omega
    have he : e ≤ M := by unfold e; omega
    have ht' : block v (x i+d) L = block v (x l+e) L := by
      unfold d e
      rwa [Nat.add_sub_of_le ri.le, Nat.add_sub_of_le rl.le]
    have hde : d = e := le_antisymm
      (le_of_not_gt fun hlt => no l i e d he hd hlt ht'.symm)
      (le_of_not_gt fun hlt => no i l d e hd he hlt ht')
    unfold d e at hde
    omega
  by_contra! big
  have all (z : α) : ∃ i, f i = z := by
    by_contra! miss
    obtain ⟨r,_,hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := univ) (t := univ.erase z) (n := c) (f := f)
      (fun i _ => mem_erase.mpr ⟨miss i,mem_univ _⟩)
      (by simpa [card_erase_of_mem] using big)
    apply (not_le_of_gt hr)
    apply cap
    intro i hi l hl
    exact offsets i l ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  obtain ⟨i, rfl⟩ := all j
  obtain ⟨l, rfl⟩ := all k
  have mi := hm (f i)
  have ml := hm (f l)
  have li := left i
  have ll := left l
  have ri := right i
  have rl := right l
  have hj : block v (a i+(h (f i)).length) (M+L) = block v y (M+L) := by
    apply le_antisymm (shorten (my _ (cov i).right) (by omega))
    rw [← edge]
    exact tailMax (cov i) incoming li ri.le (by omega) (mx i)
  have hk : block v y ((h (f l)).length+L) = block v (a l) ((h (f l)).length+L) := by
    apply startEq outgoing (cov l)
    apply le_antisymm (tailMax (cov l) outgoing ll rl.le (by omega) (mx l))
    have hh' := shorten (my _ (cov l).left) (show (h (f l)).length+L ≤ H by omega)
    rw [split v (a l), split v y, (cov l).word, outgoing.word] at hh'
    exact cancel hh'
  let s := x l-a l
  have hs : s ≤ (h (f l)).length := by unfold s; omega
  have hli := slide (i := 0) (j := L) (eqW l i) (by omega)
  have step := slide (i := s) (j := L) hk (by omega)
  rw [show a l+s = x l by unfold s; omega] at step
  have ret := (slide (i := s) (j := L) hj (by omega)).trans (step.trans hli)
  let p := a i+(h (f i)).length+s-x i
  apply aper (x i) p (by unfold p; omega) (by unfold p; omega)
  unfold Match p
  rw [Nat.add_sub_of_le (show x i ≤ a i+(h (f i)).length+s by omega)]
  exact beq.mp ret.symm

end Maxima
#print axioms twoMaxima

section Cuts
variable {h : α → List β} {w : ℕ → α} {v : ℕ → β} {M : ℕ}

def cut (h : α → List β) (w : ℕ → α) (i : ℕ) :=
  ((block w 0 i).flatMap h).length

@[simp] theorem cut_zero : cut h w 0 = 0 := by simp [cut,block]

theorem cut_add (h : α → List β) (w : ℕ → α) (i d : ℕ) :
    cut h w (i+d) = cut h w i + ((block w i d).flatMap h).length := by
  unfold cut
  rw [split w 0 i d, Nat.zero_add, List.flatMap_append, List.length_append]

theorem cut_step (h : α → List β) (w : ℕ → α) (i : ℕ) :
    cut h w (i+1) = cut h w i + (h (w i)).length := by
  rw [cut_add]
  simp [block,List.range_succ]

theorem nonempty (inj : Function.Injective (List.flatMap h)) (a : α) :
    0 < (h a).length := by
  by_contra! he
  have e : [a] = [] := inj (by simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)])
  contradiction

theorem strict (inj : Function.Injective (List.flatMap h)) (w : ℕ → α) :
    StrictMono (cut h w) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [cut_step]
  exact Nat.lt_add_of_pos_right (nonempty inj _)

theorem cover (inj : Function.Injective (List.flatMap h)) (w : ℕ → α) (x : ℕ) :
    ∃ i, cut h w i ≤ x ∧ x < cut h w (i+1) := by
  have he : ∃ i, x < cut h w (i+1) := ⟨x, (strict inj w).id_le (x+1)⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  by_cases hz : Nat.find he = 0
  · simp [hz]
  have e := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)] at e
  exact le_of_not_gt e

theorem cut_bound (hm : ∀ a, (h a).length ≤ M) (w : ℕ → α) (i d : ℕ) :
    cut h w (i+d) ≤ cut h w i + M*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, cut_step, Nat.mul_succ]
    have := hm (w (i+d))
    omega

theorem image_block (im : Image h w v) (i d : ℕ) :
    (block w i d).flatMap h = block v (cut h w i) (cut h w (i+d) - cut h w i) := by
  rw [cut_add, Nat.add_sub_cancel_left]
  apply List.ext_getElem (by simp)
  intro j hj _
  have hi : ∀ n r, ((block w 0 n).flatMap h)[r]? ≠ none →
      ((block w 0 n).flatMap h)[r]? = some (v r) := by
    simpa only [Image, block, Nat.zero_add] using im
  specialize hi (i+d) (cut h w i+j)
  rw [split w 0 i d, Nat.zero_add, List.flatMap_append] at hi
  rw [List.getElem?_append_right (show ((block w 0 i).flatMap h).length ≤ cut h w i+j
      from Nat.le_add_right _ _)] at hi
  unfold cut at *
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj] at hi
  rw [bget]
  exact Option.some.inj (hi (by simp))

theorem tile (im : Image h w v) (i : ℕ) :
    block v (cut h w i) (h (w i)).length = h (w i) := by
  have e := image_block im i 1
  rw [cut_step, Nat.add_sub_cancel_left] at e
  simpa [block,List.range_succ] using e.symm

variable {s p m : ℕ}
theorem phase_le (per : Match v s p m) {x y : ℕ}
    (hx : s ≤ x) (hy : y < s+p+m) (le : x ≤ y) (eq : x ≡ y [MOD p]) :
    v x = v y := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' le).mp eq
  have ey : y = x+p*j := by omega
  subst y
  clear hj le eq
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ] at hy ⊢
    have h := per (x+p*j-s) (by omega)
    rw [Nat.add_sub_of_le (by omega : s ≤ x+p*j),
      show s+p+(x+p*j-s) = x+(p*j+p) by omega] at h
    exact (ih (by omega)).trans h

theorem phase (per : Match v s p m) {x y : ℕ}
    (hx : s ≤ x) (hy : s ≤ y) (ux : x < s+p+m) (uy : y < s+p+m)
    (eq : x ≡ y [MOD p]) : v x = v y := by
  rcases le_total x y with le | le
  · exact phase_le per hx uy le eq
  · exact (phase_le per hy ux le eq.symm).symm

def Inside (s p m r x : ℕ) := s ≤ x ∧ x ≤ s+p+m ∧ x ≡ r [MOD p]

theorem readPair {r a b c d i : ℕ}
    (ha : Inside s p m r a) (hb : Inside s p m r b)
    (hc : Inside s p m r c) (hd : Inside s p m r d) (hab : a ≤ b)
    (v : ℕ → β) (hi : i < (block v a (b-a) ++ block v c (d-c)).length) :
    ∃ x, s ≤ x ∧ x < s+p+m ∧ x ≡ r+i [MOD p] ∧
      (block v a (b-a) ++ block v c (d-c))[i] = v x := by
  obtain ⟨la,_,ea⟩ := ha
  obtain ⟨_,ub,eb⟩ := hb
  obtain ⟨lc,_,ec⟩ := hc
  obtain ⟨_,ud,_⟩ := hd
  by_cases he : i < (block v a (b-a)).length
  · rw [List.getElem_append_left he, bget]
    simp only [blen] at he
    exact ⟨_,by omega,by omega,ea.add_right i,rfl⟩
  · rw [List.getElem_append_right (le_of_not_gt he), bget, blen]
    simp only [List.length_append,blen] at he hi
    refine ⟨c+(i-(b-a)),by omega,by omega,?_,rfl⟩
    have div := (Nat.modEq_iff_dvd' hab).mp (ea.trans eb.symm)
    have e : 0 ≡ b-a [MOD p] := (Nat.modEq_zero_iff_dvd.mpr div).symm
    have e' := e.add_right (i-(b-a))
    rw [Nat.zero_add, Nat.add_sub_of_le (by omega : b-a ≤ i)] at e'
    exact ec.add e'

theorem commute (per : Match v s p m) {r a b c d : ℕ}
    (ha : Inside s p m r a) (hb : Inside s p m r b)
    (hc : Inside s p m r c) (hd : Inside s p m r d) (hab : a ≤ b) (hcd : c ≤ d) :
    block v a (b-a) ++ block v c (d-c) = block v c (d-c) ++ block v a (b-a) := by
  apply List.ext_getElem (by simp [Nat.add_comm])
  intro i hi hj
  obtain ⟨x,lx,ux,ex,hx⟩ := readPair ha hb hc hd hab v hi
  obtain ⟨y,ly,uy,ey,hy⟩ := readPair hc hd ha hb hcd v hj
  rw [hx,hy]
  exact phase per lx ly ux uy (ex.trans ey.symm)

theorem transfer (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (per : Match v s p m) {r a b c d : ℕ}
    (ha : Inside s p m r (cut h w a)) (hb : Inside s p m r (cut h w b))
    (hc : Inside s p m r (cut h w c)) (hd : Inside s p m r (cut h w d))
    (hab : a ≤ b) (hcd : c ≤ d) (_hle : d-c ≤ b-a) :
    Match w a (d-c) (b-a-(d-c)) := by
  have e : block w a (b-a) ++ block w c (d-c) = block w c (d-c) ++ block w a (b-a) := by
    apply inj
    rw [List.flatMap_append, List.flatMap_append, image_block im, image_block im,
      Nat.add_sub_of_le hab, Nat.add_sub_of_le hcd]
    exact commute per ha hb hc hd ((strict inj w).monotone hab) ((strict inj w).monotone hcd)
  intro i hi
  have he := congrArg (fun l : List α => l[d-c+i]?) e
  rw [List.getElem?_append_left (by simp only [blen]; omega),
      List.getElem?_append_right (by simp only [blen]; omega), blen, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simp only [blen]; omega),
      List.getElem?_eq_getElem (by simp only [blen]; omega), bget,bget] at he
  simpa only [Nat.add_assoc] using (Option.some.inj he).symm

theorem shortestGap (I : Finset ℕ) (big : 1 < I.card) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, ∃ d ∈ I, a ≤ c ∧ c < d ∧ d ≤ b ∧
      (I.card-1)*(d-c) ≤ b-a := by
  classical
  let n := I.card-1
  let g := I.orderEmbOfFin (show I.card = n+1 by unfold n; omega)
  let f (i : ℕ) := if hi : i ≤ n then g ⟨i,by omega⟩ else 0
  have mem (i : ℕ) (hi : i ≤ n) : f i ∈ I := by
    unfold f g
    rw [dite_eq_left hi]
    exact I.orderEmbOfFin_mem _ _
  have mono (i j : ℕ) (hij : i < j) (hj : j ≤ n) : f i < f j := by
    unfold f
    rw [dite_eq_left (by omega : i ≤ n), dite_eq_left hj]
    exact g.strictMono (show (⟨i,by omega⟩ : Fin (n+1)) < ⟨j,by omega⟩ from hij)
  obtain ⟨i,hi,mi⟩ := exists_min_image (range n) (fun i => f (i+1)-f i)
    (by apply nonempty_range_iff.mpr; unfold n; omega)
  have hin := mem_range.mp hi
  have aux (j : ℕ) (hj : j ≤ n) : f 0+j*(f (i+1)-f i) ≤ f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      have h := mi j (mem_range.mpr (by omega))
      have := mono j (j+1) (by omega) hj
      specialize ih (by omega)
      omega
  refine ⟨_,mem 0 (by omega),_,mem n le_rfl,_,mem i hin.le,_,mem (i+1) hin,
    ?_,mono i (i+1) (by omega) hin,?_,?_⟩
  · by_cases hz : i = 0
    · simp [hz]
    exact (mono 0 i (by omega) hin.le).le
  · rcases eq_or_lt_of_le (show i+1 ≤ n from hin) with he | he
    · rw [show i+1 = n by omega]
    exact (mono (i+1) n he le_rfl).le
  · have := aux n le_rfl
    change n*_ ≤ _
    omega

def SourceBound (w : ℕ → α) (C N : ℕ) :=
  ∀ s p m, 0 < p → N ≤ p+m → Match w s p m → p+m < C*p

variable {C N : ℕ}
theorem cutCount (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hm : ∀ a, (h a).length ≤ M) (hc : 0 < C) (src : SourceBound w C N)
    (per : Match v s p m) (I : Finset ℕ) (r : ℕ)
    (inside : ∀ i ∈ I, Inside s p m r (cut h w i)) :
    I.card ≤ C ∨ (I.card ≤ N ∧ p ≤ M*N) := by
  by_cases hI : I.card ≤ C
  · exact Or.inl hI
  obtain ⟨a,ha,b,hb,c,hc',d,hd,l,e,u,gap⟩ := shortestGap I (by omega)
  have hw := transfer inj im per (inside _ ha) (inside _ hb) (inside _ hc')
    (inside _ hd) (by omega) e.le (by omega)
  have small : b-a < N := by
    by_contra! hge
    have hbad := src a (d-c) (b-a-(d-c)) (by omega) (by omega) hw
    have := Nat.mul_le_mul_right (d-c) (show C ≤ I.card-1 by omega)
    omega
  have hlen := Nat.mul_le_mul_left (I.card-1) (show 1 ≤ d-c by omega)
  rw [Nat.mul_one] at hlen
  refine Or.inr ⟨by omega,?_⟩
  have lt := strict inj w (show a < b by omega)
  have div := (Nat.modEq_iff_dvd' lt.le).mp
    ((inside a ha).2.2.trans (inside b hb).2.2.symm)
  have bound := cut_bound hm w a (b-a)
  rw [Nat.add_sub_of_le (by omega : a ≤ b)] at bound
  have := Nat.le_of_dvd (by omega : 0 < cut h w b-cut h w a) div
  have := Nat.mul_le_mul_left M small.le
  omega

theorem boundedPeriod (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hm : ∀ a, (h a).length ≤ M) (hc : 0 < C) (src : SourceBound w C N)
    (P : ℕ) :
    ∃ L, ∀ s p m, 0 < p → p ≤ P → L ≤ p+m → ¬ Match v s p m := by
  let K := P*(C+N)
  refine ⟨M+M*K,?_⟩
  intro s p m hp hu hL per
  obtain ⟨a,la,ua⟩ := cover inj w s
  have ca := cut_bound hm w a 1
  rw [Nat.mul_one] at ca
  let f (i : ℕ) := a+1+i
  let I := (range (K+1)).image f
  have hi : I.card = K+1 := by
    rw [show I = (range (K+1)).image f from rfl,card_image_of_injective _ (by
      intro x y hxy; unfold f at hxy; omega),card_range]
  obtain ⟨r,_,hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := I)
    (t := range p) (f := fun i => cut h w i % p) (n := C+N)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hp))
    (by rw [card_range, hi]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hu))
  have aux : ∀ i ∈ I.filter (fun i => cut h w i % p = r), Inside s p m r (cut h w i) := by
    intro i hi'
    obtain ⟨hi',he⟩ := mem_filter.mp hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    have hj' := mem_range.mp hj
    have b := cut_bound hm w (a+1) j
    have := Nat.mul_le_mul_left M (show j ≤ K by omega)
    have := (strict inj w).monotone (show a+1 ≤ f j from Nat.le_add_right _ _)
    refine ⟨by omega,by unfold f; omega,?_⟩
    rw [← he]
    exact (Nat.mod_mod _ _).symm
  rcases cutCount inj im hm hc src per _ r aux with h | h
  · omega
  · omega

end Cuts
#print axioms cutCount
#print axioms boundedPeriod

section Windows
variable {v : ℕ → β} {b P d x M H : ℕ}

/-- An interior position in one of b+1 equally spaced windows. -/
def Room (v : ℕ → β) (b P d x : ℕ) :=
  ∃ s p m t i, P < p ∧ Match v s p m ∧ s+d ≤ t ∧
    t+b*p+d ≤ s+p+m ∧ i ≤ b ∧ x = t+i*p

theorem Room.move {D z : ℕ} (h : Room v b P D x) (hd : d+M ≤ D)
    (lo : x ≤ z+M) (hi : z ≤ x+M) : Room v b P d z := by
  obtain ⟨s,p,m,t,i,hp,per,lt,ut,ib,ex⟩ := h
  exact ⟨s,p,m,t+z-x,i,hp,per,by omega,by omega,ib,by omega⟩

theorem Room.deep (h : Room v b P d x) : d ≤ x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := h
  omega

theorem manyRooms (bad : ¬ Upper v b 1)
    (bounded : ∀ R, ∃ L, ∀ s p m, 0 < p → p ≤ R → L ≤ p+m → ¬ Match v s p m)
    (P d : ℕ) : ∃ x, Room v b P d x := by
  unfold Upper at bad
  push Not at bad
  obtain ⟨k,hk,bad⟩ := bad (by decide)
  obtain ⟨L,hL⟩ := bounded (P+k*(2*d))
  obtain ⟨s,p,m,hp,hl,per,exp⟩ := bad L
  have big : P+k*(2*d) < p := lt_of_not_ge (fun h => hL s p m hp h hl per)
  have len : b*p+2*d ≤ p+m := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_add, show k*(b*p) = b*k*p by ring]
    rw [Nat.one_mul, Nat.add_mul, Nat.one_mul] at exp
    omega
  exact ⟨s+d,s,p,m,s+d,0,by omega,per,by omega,by omega,by omega,by simp⟩

variable {h : α → List β} {w : ℕ → α} {C N D : ℕ}

def Marked (h : α → List β) (w : ℕ → α) (v : ℕ → β) (b P d z : ℕ) :=
  Room v b P d z ∧ ∃ i, cut h w i = z

theorem manyMarked (inj : Function.Injective (List.flatMap h))
    (hm : ∀ a, (h a).length ≤ M) (w : ℕ → α)
    (rooms : ∀ d, ∃ x, Room v b P d x) (d : ℕ) :
    ∃ x, Marked h w v b P d x := by
  obtain ⟨x,hx⟩ := rooms (d+M)
  obtain ⟨i,li,ui⟩ := cover inj w x
  rw [cut_step] at ui
  have := hm (w i)
  exact ⟨_,hx.move (M := M) le_rfl (by omega : x ≤ cut h w i+M) (by omega),i,rfl⟩

theorem occRoom {e : ℕ} (im : Image h w v) (hm : ∀ a, (h a).length ≤ M)
    (hx : Room v b P D x) (hd : d+M ≤ D) (he : e+M ≤ D)
    (i : ℕ) (lo : cut h w i ≤ x) (hi : x ≤ cut h w (i+1)) :
    Occ v (Room v b P d) (Marked h w v b P e) (h (w i)) (cut h w i) := by
  rw [cut_step] at hi
  have := hm (w i)
  exact ⟨tile im i, fun j hj => hx.move hd (by omega) (by omega),
    ⟨hx.move he (by omega) (by omega),i,rfl⟩,
    ⟨hx.move he (by omega) (by omega),i+1,cut_step h w i⟩⟩

theorem copyCap {s p m t : ℕ}
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hm : ∀ a, (h a).length ≤ M) (hc : 0 < C) (src : SourceBound w C N)
    (hp : M*N < p) (per : Match v s p m) (lt : s+M ≤ t) (ut : t+b*p ≤ s+p+m)
    (g : Fin (b+1) → ℕ)
    (lo : ∀ i, cut h w (g i) ≤ t+i.val*p)
    (hi : ∀ i, t+i.val*p < cut h w (g i+1))
    (I : Finset (Fin (b+1)))
    (same : ∀ i ∈ I, ∀ j ∈ I,
      t+i.val*p-cut h w (g i) = t+j.val*p-cut h w (g j)) : I.card ≤ C := by
  rcases I.eq_empty_or_nonempty with he | ⟨j,hj⟩
  · simp [he]
  let u := t+j.val*p-cut h w (g j)
  have hu : u ≤ M := by
    have hj' := hi j
    rw [cut_step] at hj'
    have := hm (w (g j))
    unfold u; omega
  have pos (i) (hI : i ∈ I) : cut h w (g i) = t-u+i.val*p := by
    have he : t+i.val*p-cut h w (g i) = u := same i hI j hj
    have := lo i
    omega
  have card : (I.image g).card = I.card := by
    apply card_image_iff.mpr
    intro i hi' l hl' he
    have h1 := pos i hi'
    rw [he, pos l hl'] at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (Nat.add_left_cancel h1.symm))
  have hI : ∀ i ∈ I.image g, Inside s p m (t-u) (cut h w i) := by
    intro i hi'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi'
    rw [pos l hl]
    have := Nat.mul_le_mul_right p (show l.val ≤ b by omega)
    exact ⟨by omega,by omega,Nat.add_mul_mod_self_right _ _ _⟩
  rcases cutCount inj im hm hc src per _ _ hI with h | h
  · rwa [card] at h
  · omega

theorem sameCopies {s p m t i j : ℕ}
    (per : Match v s p m) (lt : s ≤ t) (ut : t+b*p+H ≤ s+p+m)
    (hi : i ≤ b) (hj : j ≤ b) : block v (t+i*p) H = block v (t+j*p) H := by
  apply beq.mpr
  intro a ha
  have := Nat.mul_le_mul_right p hi
  have := Nat.mul_le_mul_right p hj
  have ei : t+i*p ≡ t [MOD p] := Nat.add_mul_mod_self_right _ _ _
  have ej : t+j*p ≡ t [MOD p] := Nat.add_mul_mod_self_right _ _ _
  exact phase per (by omega) (by omega) (by omega) (by omega) ((ei.trans ej.symm).add_right a)

theorem windowBound [Fintype α] [Finite β] [LinearOrder β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hm : ∀ a, (h a).length ≤ M) (hc : 0 < C) (src : SourceBound w C N)
    {L : ℕ} (aper : ∀ z p, 0 < p → p ≤ 2*M → ¬ Match v z p L)
    (rooms : ∀ d, ∃ x, Room v b (M*N) d x) :
    b+1 ≤ (Fintype.card α-1)*C := by
  let H := 2*M+L
  let P := M*N
  obtain ⟨d,wd⟩ := peak v H (Room v b P) rooms
  obtain ⟨e,be⟩ := peak v H (Marked h w v b P) (manyMarked inj hm w rooms)
  let D := d+e+M+H+1
  have hd : d+M ≤ D := by unfold D; omega
  have he : e+M ≤ D := by unfold D; omega
  have hH : H ≤ D := by unfold D; omega
  obtain ⟨y,⟨hy,r,hr⟩,my⟩ := be D
  have hr0 : r ≠ 0 := by
    intro hz
    have := hy.deep
    rw [hz,cut_zero] at hr
    unfold D at *
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  subst y
  have incoming := occRoom im hm hy hd he r ((strict inj w).monotone (by omega)) le_rfl
  have outgoing := occRoom im hm hy hd he (r+1) le_rfl ((strict inj w).monotone (by omega))
  obtain ⟨z,⟨s,p,m,t,j,hp,per,lt,ut,jb,ez⟩,mz⟩ := wd D
  subst z
  let x (i : Fin (b+1)) := t+i.val*p
  choose g lo hi using fun i => cover inj w (x i)
  have mx (i) : Best v H (Room v b P d) (x i) := by
    intro a ha
    apply le_trans (mz a ha)
    exact (sameCopies per (by omega : s ≤ t) (by omega : t+b*p+H ≤ s+p+m)
      jb (show i.val ≤ b by omega)).le
  have cov (i) : Occ v (Room v b P d) (Marked h w v b P e) (h (w (g i))) (cut h w (g i)) :=
    occRoom im hm (show Room v b P D (x i) from
      ⟨s,p,m,t,i.val,hp,per,lt,ut,by omega,rfl⟩) hd he (g i) (lo i) (hi i).le
  exact twoMaxima h hm (H := H) le_rfl x (fun i => cut h w (g i)) (fun i => w (g i))
    cov lo (fun i => by simpa only [cut_step] using hi i) mx aper
    (copyCap inj im hm hc src hp per (by omega : s+M ≤ t) (by omega : t+b*p ≤ s+p+m)
      g lo hi) _ _ _ _ incoming (cut_step h w r).symm outgoing my

end Windows
#print axioms windowBound

variable {h : α → List β} {w : ℕ → α} {v : ℕ → β} {C a b : ℕ}

/-- The structural upper estimate at any strict integral threshold on the input. -/
theorem upper [Fintype α] [Finite β] [LinearOrder β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hc : 0 < C) (src : Below w C) :
    Upper v ((Fintype.card α-1)*C) 1 := by
  obtain ⟨N,src⟩ := src
  let M := univ.sup (fun a => (h a).length)
  have hm (a) : (h a).length ≤ M := le_sup (f := fun a => (h a).length) (mem_univ a)
  have bounded := boundedPeriod inj im hm hc (N := N) src
  obtain ⟨L,hL⟩ := bounded (2*M)
  have aper (z p : ℕ) (hp : 0 < p) (hu : p ≤ 2*M) : ¬ Match v z p L :=
    hL z p L hp hu (by omega)
  by_contra bad
  have hbad := windowBound inj im hm hc (N := N) src aper (manyRooms bad bounded (M*N))
  omega

theorem below_of_upper (hw : Upper w a b) (ha : a < C*b) : Below w C := by
  obtain ⟨hb,h⟩ := hw
  obtain ⟨N,hN⟩ := h (b+1) (by omega)
  refine ⟨N,fun s p m hp hl per => ?_⟩
  have he := hN s p m hp hl per
  have lt : a*(b+1)+b < C*b*(b+1) := by
    have := Nat.mul_le_mul_right (b+1) (show a+1 ≤ C*b from ha)
    rw [Nat.succ_mul] at this
    omega
  have lt' := Nat.mul_lt_mul_of_pos_right lt hp
  rw [show C*b*(b+1)*p = b*(b+1)*(C*p) by ring] at lt'
  exact lt_of_not_ge (fun hge => (not_lt_of_ge (Nat.mul_le_mul_left (b*(b+1)) hge))
    (lt_of_le_of_lt he lt'))

theorem upper_of_rational [Fintype α] [Finite β] [LinearOrder β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v) (hw : Upper w a b) :
    Upper v ((Fintype.card α-1)*(a/b+1)) 1 := by
  apply upper inj im (Nat.succ_pos _)
  apply below_of_upper hw
  rw [Nat.succ_mul, Nat.mul_comm (a/b)]
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a hw.1
  omega

#print axioms upper
#print axioms upper_of_rational

def Lower (v : ℕ → β) (c e : ℕ) : Prop :=
  0 < e ∧ ∀ N : ℕ, ∃ s p m, 0 < p ∧ N ≤ p+m ∧ Match v s p m ∧ c*p ≤ e*(p+m)

variable {c e : ℕ}
theorem compare_bounds (hw : Upper w a b) (lw : Lower w c e) : c*b ≤ a*e := by
  by_contra! big
  let k := b*e+1
  obtain ⟨N,hn⟩ := hw.2 k (by unfold k; omega)
  obtain ⟨s,p,m,hp,hm,per,exp⟩ := lw.2 N
  have h1 := Nat.mul_le_mul_left (b*k) exp
  have h2 := Nat.mul_le_mul_left e (hn s p m hp hm per)
  rw [show b*k*(e*(p+m)) = e*(b*k*(p+m)) by ring,
      show b*k*(c*p) = c*b*k*p by ring] at h1
  rw [show e*((a*k+b)*p) = (a*e*k+b*e)*p by ring] at h2
  have h3 := Nat.le_of_mul_le_mul_right (h1.trans h2) hp
  have h4 := Nat.mul_le_mul_right k (show a*e+1 ≤ c*b from big)
  rw [Nat.succ_mul] at h4
  unfold k at *
  omega

theorem one_le (hw : Upper w a b) : b ≤ a := by
  have lw : Lower w 1 1 := by
    refine ⟨by decide,fun N => ⟨0,N+1,0,by omega,by omega,?_,by omega⟩⟩
    intro i hi; omega
  simpa using compare_bounds hw lw

/-- Uniform upper half of the rational characterization of the supremum. -/
theorem ratio [Fintype α] [Finite β] [LinearOrder β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hw : Upper w a b) (lv : Lower v c e) :
    c*b ≤ 2*(Fintype.card α-1)*a*e := by
  have le := compare_bounds (upper_of_rational inj im hw) lv
  rw [Nat.mul_one] at le
  have hm : (a/b+1)*b ≤ 2*a := by
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self a b
    have := one_le hw
    omega
  refine (Nat.mul_le_mul_right b le).trans ?_
  calc
    _ = (Fintype.card α-1)*e*((a/b+1)*b) := by ring
    _ ≤ (Fintype.card α-1)*e*(2*a) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

#print axioms ratio
end WordsUpper
