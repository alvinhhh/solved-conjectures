import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import CatalanAvoid
import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Tactic.Omega

/-! Positive runs of up-steps and down-steps in nonempty paths.
The last valley ends at ground level and is excluded from the monotonicity test. -/
namespace CatalanPeaks
open List

abbrev Mountains := List (ℕ × ℕ)

def ups (w : Mountains) : ℕ := (w.map Prod.fst).sum
def downs (w : Mountains) : ℕ := (w.map Prod.snd).sum

def weak (w : Mountains) : ℕ :=
  (w.map fun p => if p.1 ≤ p.2 then 1 else 0).sum

def Valid (w : Mountains) : Prop :=
  w ≠ [] ∧ (∀ p ∈ w, 0 < p.1 ∧ 0 < p.2) ∧ ups w = downs w ∧
    ∀ p ∈ w.dropLast, p.2 ≤ p.1

/-- Each internal entry stores (down-run length minus one, valley increase).
The second field stores the last up-run length minus one. -/
abbrev PeakCode := Mountains × ℕ

def close (x : PeakCode) : Mountains :=
  (x.1.map fun p => (p.1 + 1 + p.2, p.1 + 1)) ++ [(x.2+1, x.2+1+downs x.1)]

def weight (x : PeakCode) : ℕ := ups x.1 + x.1.length + downs x.1 + x.2 + 1

def weakInside (x : PeakCode) : ℕ := (x.1.map fun p => if p.2 = 0 then 1 else 0).sum

def strongInside (x : PeakCode) : ℕ := (x.1.map fun p => if p.2 = 0 then 0 else 1).sum

end CatalanPeaks


/-! A canonical code for 120-avoiders. A blank extends the first
mountain, a marked natural number starts a new mountain. -/
namespace CatalanPeaks
open List CatalanReturn

abbrev Marks := List (Option ℕ)

def ValidWord (w : Word) : Prop := Cat w ∧ Avoid .p120 w ∧ w ≠ []

def lastLetter (w : Word) : ℕ := w.getLastD 0

def wrap : Option ℕ → Word → Word
  | none, w => node [] w
  | some 0, w => node w []
  | some (h+1), w => node (replicate (h+1) 0) w

def unwrap (w : Word) : Option ℕ × Word :=
  let p := cut w.tail
  if p.1 = [] then (none,p.2) else
  if p.2 = [] then (some 0,p.1) else (some p.1.length,p.2)

theorem wrap_valid {w : Word} (hw : ValidWord w) (e : Option ℕ) : ValidWord (wrap e w) := by
  obtain ⟨hc,ha,_⟩ := hw
  rcases e with _ | (_ | k)
  · exact ⟨make_cat cat_nil hc, (avoid_node _ cat_nil hc).mpr
      ⟨avoid_nil _,ha,Or.inr (by simp [Flat])⟩,cons_ne_nil _ _⟩
  · exact ⟨make_cat hc cat_nil,(avoid_node _ hc cat_nil).mpr
      ⟨ha,avoid_nil _,Or.inl rfl⟩,cons_ne_nil _ _⟩
  · have hf := flat_zero (k+1)
    exact ⟨make_cat (flat_cat hf) hc,(avoid_node _ (flat_cat hf) hc).mpr
      ⟨flat_avoid _ hf,ha,Or.inr hf⟩,cons_ne_nil _ _⟩

theorem unwrap_wrap {w : Word} (hw : ValidWord w) (e : Option ℕ) :
    unwrap (wrap e w) = (e,w) := by
  have hn := hw.2.2
  have hcut (u v : Word) (hv : Cat v) : cut (node u v).tail = (u,v) := cut_lift u hv
  rcases e with _ | (_ | k)
  · simp [wrap,unwrap,hcut _ _ hw.1]
  · simp [wrap,unwrap,hcut _ _ cat_nil,hn]
  · simp [wrap,unwrap,hcut _ _ hw.1,hn]

theorem wrap_longer {w : Word} (hw : ValidWord w) (e : Option ℕ) :
    w.length < (wrap e w).length ∧ wrap e w ≠ [0] := by
  have h : w.length < (wrap e w).length := by
    rcases e with _ | (_ | k) <;> simp [wrap,node_length]
    omega
  refine ⟨h,fun he => ?_⟩
  have h' := length_pos_iff.mpr hw.2.2
  rw [he] at h
  simp only [length_cons,length_nil] at h
  omega

theorem split_word {v : Word} (hv : ValidWord v) (hn : v ≠ [0]) :
    ∃ (e : Option ℕ) (w : Word), ValidWord w ∧ v = wrap e w := by
  obtain ⟨u,t,rfl,hu,ht⟩ := first_return hv.1 hv.2.2
  obtain ⟨au,at',h⟩ := (avoid_node _ hu ht).mp hv.2.1
  by_cases he : t=[]
  · subst t
    refine ⟨some 0,u,⟨hu,au,?_⟩,rfl⟩
    rintro rfl
    exact hn rfl
  have hf : Flat u := (show t=[] ∨ Flat u from h).resolve_left he
  have hw : ValidWord t := ⟨ht,at',he⟩
  have hr := flat_rep hf
  generalize u.length = k at hr
  rw [hr]
  cases k with
  | zero => exact ⟨none,t,hw,rfl⟩
  | succ k => exact ⟨some (k+1),t,hw,rfl⟩

def readWord : Marks → Word
  | [] => [0]
  | e::z => wrap e (readWord z)

theorem read_valid (z : Marks) : ValidWord (readWord z) := by
  induction z with
  | nil => exact ⟨flat_cat (flat_zero 1),flat_avoid _ (flat_zero 1),cons_ne_nil _ _⟩
  | cons e z ih => exact wrap_valid ih e

def wordFuel : ℕ → Word → Marks
  | 0, _ => []
  | n+1, w => if w=[0] then [] else (unwrap w).1 :: wordFuel n (unwrap w).2

def getMarks (w : Word) := wordFuel w.length w

theorem wordFuel_read (z : Marks) (n : ℕ) (hn : (readWord z).length ≤ n) :
    wordFuel n (readWord z) = z := by
  induction n generalizing z with
  | zero =>
    have ht := length_pos_iff.mpr (read_valid z).2.2
    omega
  | succ n ih =>
    cases z with
    | nil => rfl
    | cons e z =>
      have ht := read_valid z
      have h := wrap_longer ht e
      rw [readWord] at hn ⊢
      rw [wordFuel,ite_eq_right h.2,unwrap_wrap ht e]
      exact congrArg (List.cons e) (ih z (by omega))

theorem read_wordFuel {v : Word} (hv : ValidWord v) (n : ℕ) (hn : v.length ≤ n) :
    readWord (wordFuel n v) = v := by
  induction n generalizing v with
  | zero =>
    have ht := length_pos_iff.mpr hv.2.2
    omega
  | succ n ih =>
    by_cases he : v=[0]
    · subst v; rfl
    obtain ⟨e,w,hw,rfl⟩ := split_word hv he
    have h := wrap_longer hw e
    rw [wordFuel,ite_eq_right he,unwrap_wrap hw e]
    exact congrArg (wrap e) (ih (v := w) hw (by omega))

theorem read_get (w : Word) (hw : ValidWord w) : readWord (getMarks w) = w :=
  read_wordFuel hw _ (Nat.le_refl _)

theorem get_read (z : Marks) : getMarks (readWord z) = z :=
  wordFuel_read z _ (Nat.le_refl _)

def wordEquiv : {w : Word // ValidWord w} ≃ Marks where
  toFun v := getMarks v.val
  invFun z := ⟨readWord z,read_valid z⟩
  left_inv v := Subtype.ext (read_get v.val v.property)
  right_inv := get_read

theorem last_append (a : ℕ) (u : Word) {w : Word} (hw : w ≠ []) :
    (u ++ w).getLastD a = lastLetter w := by
  induction u generalizing a with
  | nil =>
    cases w with
    | nil => contradiction
    | cons x t => simp only [lastLetter, nil_append, getLastD_cons]
  | cons x u ih => rw [cons_append,getLastD_cons,ih]

theorem last_node (u : Word) {w : Word} (hw : w ≠ []) :
    lastLetter (node u w) = lastLetter w := by
  rw [lastLetter,node,getLastD_cons,last_append _ _ hw]

theorem last_lift {w : Word} (hw : w ≠ []) : lastLetter (node w []) = lastLetter w + 1 := by
  have hl : liftWord w ≠ [] := by simpa [liftWord] using hw
  rw [lastLetter,node,append_nil,getLastD_cons]
  have he' := last_append 1 [] hl
  change (liftWord w).getLastD 1 = lastLetter (liftWord w) at he'
  change lastLetter (liftWord w) = _
  rw [← he']
  exact getLastD_map (f := Nat.succ) (l := w) (a := 0)

end CatalanPeaks


namespace CatalanPeaks

def expandRun (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 1 + p.2, p.1 + 1)

def contractRun (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2 - 1, p.1 - p.2)

theorem ups_append (u v : Mountains) :
    ups (u ++ v) = ups u + ups v := by
  simp only [ups, List.map_append, List.sum_append]

theorem downs_append (u v : Mountains) :
    downs (u ++ v) = downs u + downs v := by
  simp only [downs, List.map_append, List.sum_append]

theorem weak_append (u v : Mountains) :
    weak (u ++ v) = weak u + weak v := by
  simp only [weak, List.map_append, List.sum_append]

theorem ups_one (p : ℕ × ℕ) : ups [p] = p.1 := by
  simp only [ups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

theorem downs_one (p : ℕ × ℕ) : downs [p] = p.2 := by
  simp only [downs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

theorem ups_expand (l : Mountains) :
    ups (l.map expandRun) = ups l + l.length + downs l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (p.1 + 1 + p.2) + ups (l.map expandRun) =
      (p.1 + ups l) + (l.length + 1) + (p.2 + downs l)
    rw [ih]
    omega

theorem downs_expand (l : Mountains) :
    downs (l.map expandRun) = ups l + l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (p.1 + 1) + downs (l.map expandRun) =
      (p.1 + ups l) + (l.length + 1)
    rw [ih]
    omega

theorem weak_expand (l : Mountains) :
    weak (l.map expandRun) =
      (l.map fun p => if p.2 = 0 then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (if p.1 + 1 + p.2 ≤ p.1 + 1 then 1 else 0) +
        weak (l.map expandRun) =
      (if p.2 = 0 then 1 else 0) +
        (l.map fun q => if q.2 = 0 then 1 else 0).sum
    rw [ih]
    have h : (p.1 + 1 + p.2 ≤ p.1 + 1) ↔ p.2 = 0 := by omega
    simp only [h]

theorem inside_partition (l : Mountains) :
    (l.map fun p => if p.2 = 0 then 0 else 1).sum +
      (l.map fun p => if p.2 = 0 then 1 else 0).sum = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h : p.2 = 0 <;> simp only [h, ite_true, ite_false] <;> omega

theorem dropLast_append_one (l : Mountains) (p : ℕ × ℕ) :
    (l ++ [p]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    cases l with
    | nil => rfl
    | cons r l => exact congrArg (List.cons q) ih

theorem getLast_append_one (l : Mountains) (p : ℕ × ℕ) :
    (l ++ [p]).getLast? = some p := by
  calc
    (l ++ [p]).getLast? = [p].getLast?.or l.getLast? := List.getLast?_append
    _ = some p := rfl

theorem close_ups (x : PeakCode) : ups (close x) = weight x := by
  rcases x with ⟨l, n⟩
  change ups (l.map expandRun ++ [(n + 1, n + 1 + downs l)]) = weight (l, n)
  rw [ups_append, ups_expand, ups_one]
  simp only [weight]
  omega

theorem close_downs (x : PeakCode) : downs (close x) = weight x := by
  rcases x with ⟨l, n⟩
  change downs (l.map expandRun ++ [(n + 1, n + 1 + downs l)]) = weight (l, n)
  rw [downs_append, downs_expand, downs_one]
  simp only [weight]
  omega

theorem close_weak (x : PeakCode) : weak (close x) = weakInside x + 1 := by
  rcases x with ⟨l, n⟩
  change weak (l.map expandRun ++ [(n + 1, n + 1 + downs l)]) =
    weakInside (l, n) + 1
  rw [weak_append, weak_expand]
  have h : n + 1 ≤ n + 1 + downs l := by omega
  simp only [weak, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, h, ite_true, Nat.add_zero, weakInside]

theorem close_length (x : PeakCode) :
    (close x).length = strongInside x + weakInside x + 1 := by
  rcases x with ⟨l, n⟩
  simp only [close, List.length_append, List.length_map, List.length_cons,
    List.length_nil, strongInside, weakInside]
  have h := inside_partition l
  omega

theorem close_valid (x : PeakCode) : Valid (close x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp only [close, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hl
    omega
  · intro p hp
    change p ∈ x.1.map expandRun ++ [(x.2 + 1, x.2 + 1 + downs x.1)] at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      change 0 < q.1 + 1 + q.2 ∧ 0 < q.1 + 1
      constructor <;> omega
    · simp only [List.mem_singleton] at hp
      rcases hp with rfl
      constructor <;> dsimp only <;> omega
  · rw [close_ups, close_downs]
  · intro p hp
    change p ∈ (x.1.map expandRun ++ [(x.2 + 1, x.2 + 1 + downs x.1)]).dropLast at hp
    rw [dropLast_append_one] at hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    change q.1 + 1 ≤ q.1 + 1 + q.2
    omega

theorem contract_expand (p : ℕ × ℕ) : contractRun (expandRun p) = p := by
  apply Prod.ext
  · change (p.1 + 1) - 1 = p.1
    omega
  · change (p.1 + 1 + p.2) - (p.1 + 1) = p.2
    omega

theorem contract_expand_list (l : Mountains) :
    (l.map expandRun).map contractRun = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change contractRun (expandRun p) :: (l.map expandRun).map contractRun = p :: l
    rw [contract_expand, ih]

/-- Recover the internal runs from `dropLast` and the last up-run from `getLast?`. -/
def unclose (w : Mountains) : PeakCode :=
  (w.dropLast.map contractRun, (w.getLast?.getD (0, 0)).1 - 1)

theorem unclose_close (x : PeakCode) : unclose (close x) = x := by
  rcases x with ⟨l, n⟩
  have hdrop : (close (l, n)).dropLast = l.map expandRun := by
    exact dropLast_append_one (l.map expandRun) (n + 1, n + 1 + downs l)
  have hlast : (close (l, n)).getLast? = some (n + 1, n + 1 + downs l) := by
    exact getLast_append_one (l.map expandRun) (n + 1, n + 1 + downs l)
  apply Prod.ext
  · change (close (l, n)).dropLast.map contractRun = l
    rw [hdrop, contract_expand_list]
  · change ((close (l, n)).getLast?.getD (0, 0)).1 - 1 = n
    rw [hlast]
    change (n + 1) - 1 = n
    omega

theorem close_inj : Function.Injective close := by
  intro x y h
  calc
    x = unclose (close x) := (unclose_close x).symm
    _ = unclose (close y) := congrArg unclose h
    _ = y := unclose_close y

theorem expand_contract (p : ℕ × ℕ) (hp : 0 < p.2) (hle : p.2 ≤ p.1) :
    expandRun (contractRun p) = p := by
  apply Prod.ext
  · change (p.2 - 1) + 1 + (p.1 - p.2) = p.1
    omega
  · change (p.2 - 1) + 1 = p.2
    omega

theorem expand_contract_list (l : Mountains) :
    (∀ p ∈ l, 0 < p.2 ∧ p.2 ≤ p.1) →
      (l.map contractRun).map expandRun = l := by
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 < q.2 ∧ q.2 ≤ q.1 := by
      intro q hq
      exact h q (List.mem_cons_of_mem p hq)
    change expandRun (contractRun p) :: (l.map contractRun).map expandRun = p :: l
    rw [expand_contract p hp.1 hp.2, ih hl]

theorem nil_or_append_one (w : Mountains) :
    w = [] ∨ ∃ l p, w = l ++ [p] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons p w ih =>
    rcases ih with h | ⟨l, q, h⟩
    · rw [h]
      exact Or.inr ⟨[], p, rfl⟩
    · exact Or.inr ⟨p :: l, q, by rw [h]; rfl⟩

theorem close_onto {w : Mountains} (hw : Valid w) : ∃ x, close x = w := by
  rcases nil_or_append_one w with hempty | ⟨l, p, hlast⟩
  · exact False.elim (hw.1 hempty)
  · rcases p with ⟨a, b⟩
    subst w
    rcases hw with ⟨_, hpos, hbalance, hinside⟩
    have hl : ∀ p ∈ l, 0 < p.2 ∧ p.2 ≤ p.1 := by
      intro p hp
      have hpfull : p ∈ l ++ [(a, b)] := List.mem_append.mpr (Or.inl hp)
      have hpinside : p ∈ (l ++ [(a, b)]).dropLast := by
        rw [dropLast_append_one]
        exact hp
      exact ⟨(hpos p hpfull).2, hinside p hpinside⟩
    have ha : 0 < a :=
      (hpos (a, b) (List.mem_append.mpr (Or.inr (by simp only [List.mem_singleton])))).1
    let k : Mountains := l.map contractRun
    have hk : k.map expandRun = l := expand_contract_list l hl
    have hu := congrArg ups hk
    have hd := congrArg downs hk
    rw [ups_expand] at hu
    rw [downs_expand] at hd
    have hbal : ups l + a = downs l + b := by
      simpa only [ups_append, downs_append, ups_one, downs_one] using hbalance
    have hb : b = a + downs k := by omega
    have haone : a - 1 + 1 = a := by omega
    refine ⟨(k, a - 1), ?_⟩
    change k.map expandRun ++ [(a - 1 + 1, a - 1 + 1 + downs k)] = l ++ [(a, b)]
    rw [hk, haone, hb]

theorem close_unclose {w : Mountains} (hw : Valid w) : close (unclose w) = w := by
  obtain ⟨x, rfl⟩ := close_onto hw
  rw [unclose_close]

end CatalanPeaks


/-! Between the first-return operations and the run lengths of the path,
a blank lengthens the first block and a number gives a new block. -/
namespace CatalanPeaks
open List CatalanReturn

def grow : Option ℕ → PeakCode → PeakCode
  | none, ([],s) => ([],s+1)
  | none, ((t,h)::l,s) => ((t+1,h)::l,s)
  | some h, (l,s) => ((0,h)::l,s)

def makePeaks : Marks → PeakCode
  | [] => ([],0)
  | e :: z => grow e (makePeaks z)

def mountainMarks : Mountains → ℕ → Marks
  | [],s => replicate s none
  | (t,h)::l,s => replicate t none ++ some h :: mountainMarks l s

def splitPeaks (x : PeakCode) := mountainMarks x.1 x.2

theorem split_grow (e : Option ℕ) (x : PeakCode) :
    splitPeaks (grow e x) = e :: splitPeaks x := by
  rcases x with ⟨_ | ⟨⟨t,h⟩,l⟩,s⟩ <;> cases e <;>
    simp [splitPeaks, grow, mountainMarks, replicate_succ]

theorem split_make (z : Marks) : splitPeaks (makePeaks z) = z := by
  induction z with
  | nil => rfl
  | cons e z ih => rw [makePeaks,split_grow,ih]

theorem make_mountain (l : Mountains) (s : ℕ) :
    makePeaks (mountainMarks l s) = (l,s) := by
  induction l with
  | nil =>
    simp only [mountainMarks]
    induction s with
    | zero => rfl
    | succ s ih => rw [replicate_succ,makePeaks,ih]; rfl
  | cons p l ih =>
    obtain ⟨t,h⟩ := p
    simp only [mountainMarks]
    induction t with
    | zero => rw [replicate_zero,nil_append,makePeaks,ih]; rfl
    | succ t ht => rw [replicate_succ,cons_append,makePeaks,ht]; rfl

theorem make_split (x : PeakCode) : makePeaks (splitPeaks x) = x :=
  make_mountain x.1 x.2

def codeEquiv : Marks ≃ PeakCode where
  toFun := makePeaks
  invFun := splitPeaks
  left_inv := split_make
  right_inv := make_split

theorem grow_stats (e : Option ℕ) (x : PeakCode) :
    weight (grow e x) = weight x + (e.getD 0 + 1) ∧
    weakInside (grow e x) = weakInside x + (if e = some 0 then 1 else 0) ∧
    strongInside (grow e x) = strongInside x + (if e.getD 0 = 0 then 0 else 1) := by
  rcases x with ⟨_ | ⟨⟨t,h⟩,l⟩,s⟩ <;> rcases e with _ | (_ | r) <;>
    simp [weight, ups, downs, weakInside, strongInside, grow] <;> omega

theorem wrap_stats (e : Option ℕ) {w : Word} (hw : ValidWord w) :
    (wrap e w).length = w.length + (e.getD 0 + 1) ∧
    lastLetter (wrap e w) = lastLetter w + (if e = some 0 then 1 else 0) ∧
    desc (wrap e w) = desc w + (if e.getD 0 = 0 then 0 else 1) := by
  have hem : desc [] = 0 := rfl
  rcases e with _ | (_ | k)
  · simp [wrap,node_length,last_node _ hw.2.2,desc_node _ hw.1,hem]
  · simp [wrap,node_length,last_lift hw.2.2,desc_node _ cat_nil,hem]
  · have hf : desc (replicate (k+1) 0) = 0 := stat_flat _ (flat_zero _)
    simp [wrap,node_length,last_node _ hw.2.2,desc_node _ hw.1,hf,hw.2.2]
    omega

theorem mark_stats (z : Marks) :
    (readWord z).length = weight (makePeaks z) ∧
    lastLetter (readWord z) = weakInside (makePeaks z) ∧
    desc (readWord z) = strongInside (makePeaks z) := by
  induction z with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e z ih =>
    obtain ⟨hl,hk,hd⟩ := wrap_stats e (read_valid z)
    obtain ⟨hl',hk',hd'⟩ := grow_stats e (makePeaks z)
    simp only [readWord,makePeaks,hl,hk,hd,hl',hk',hd',ih.1,ih.2.1,ih.2.2,and_self]

def pathOf (w : Word) : Mountains := close (makePeaks (getMarks w))

def wordOf (p : Mountains) : Word := readWord (splitPeaks (unclose p))

theorem valid_pathOf (w : Word) : Valid (pathOf w) := close_valid _
theorem valid_wordOf (p : Mountains) : ValidWord (wordOf p) := read_valid _

theorem word_path {w : Word} (hw : ValidWord w) : wordOf (pathOf w) = w := by
  rw [wordOf,pathOf,unclose_close,split_make,read_get _ hw]

theorem path_word {p : Mountains} (hp : Valid p) : pathOf (wordOf p) = p := by
  rw [pathOf,wordOf,get_read,make_split,close_unclose hp]

theorem path_stats {w : Word} (hw : ValidWord w) :
    ups (pathOf w) = w.length ∧ weak (pathOf w) = lastLetter w + 1 ∧
    (pathOf w).length = lastLetter w + 1 + desc w := by
  have h := mark_stats (getMarks w)
  rw [read_get w hw] at h
  rw [pathOf,close_ups,close_weak,close_length,← h.1,← h.2.1,← h.2.2]
  exact ⟨rfl,rfl,by omega⟩

theorem word_stats {p : Mountains} (hp : Valid p) :
    ups p = (wordOf p).length ∧ weak p = lastLetter (wordOf p) + 1 ∧
    p.length = lastLetter (wordOf p) + 1 + desc (wordOf p) := by
  have h := path_stats (valid_wordOf p)
  rw [path_word hp] at h
  exact h

abbrev LastWords (n k : ℕ) :=
  {w : Word // ValidWord w ∧ w.length = n ∧ lastLetter w = k}

abbrev WeakPaths (n k : ℕ) :=
  {p : Mountains // Valid p ∧ ups p = n ∧ weak p = k}

def last_bijection (n k : ℕ) : LastWords n k ≃ WeakPaths n (k+1) where
  toFun w := by
    obtain ⟨hw,hl,hk⟩ := w.property
    have t := path_stats hw
    exact ⟨pathOf w.val,valid_pathOf _,t.1.trans hl,by rw [t.2.1,hk]⟩
  invFun p := by
    obtain ⟨hp,hu,hw⟩ := p.property
    have t := word_stats hp
    exact ⟨wordOf p.val,valid_wordOf _,t.1.symm.trans hu,Nat.succ.inj (t.2.1.symm.trans hw)⟩
  left_inv w := Subtype.ext (word_path w.property.1)
  right_inv p := Subtype.ext (path_word p.property.1)

abbrev PeakWords (n k d : ℕ) :=
  {w : Word // ValidWord w ∧ w.length = n ∧ lastLetter w = k ∧ desc w = d}

abbrev PeakPaths (n k d : ℕ) :=
  {p : Mountains // Valid p ∧ ups p = n ∧ weak p = k+1 ∧ p.length = k+1+d}

def last_descent_bijection (n k d : ℕ) : PeakWords n k d ≃ PeakPaths n k d where
  toFun w := by
    obtain ⟨hw,hl,hk,hd⟩ := w.property
    have t := path_stats hw
    exact ⟨pathOf w.val,valid_pathOf _,t.1.trans hl,by rw [t.2.1,hk],by rw [t.2.2,hk,hd]⟩
  invFun p := by
    obtain ⟨hp,hu,hw,hl⟩ := p.property
    have t := word_stats hp
    have hk := Nat.succ.inj (t.2.1.symm.trans hw)
    have hd := t.2.2.symm.trans hl
    rw [hk] at hd
    exact ⟨wordOf p.val,valid_wordOf _,t.1.symm.trans hu,hk,Nat.add_left_cancel hd⟩
  left_inv w := Subtype.ext (word_path w.property.1)
  right_inv p := Subtype.ext (path_word p.property.1)

theorem no_unshifted_one : ¬ Nonempty (LastWords 1 0 ≃ WeakPaths 1 0) := by
  rintro ⟨e⟩
  let w : LastWords 1 0 := ⟨[0],read_valid [],rfl,rfl⟩
  have hw := (word_stats (e w).property.1).2.1
  have h := (e w).property.2.2
  omega

end CatalanPeaks
