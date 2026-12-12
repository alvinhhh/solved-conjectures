import FreshPlay

/-! Batches describe a sequence of single insertions. Membership of the
arriving voter is required for a fresh block, even in the middle of a batch. -/
noncomputable section
open Finset
open scoped Classical
namespace ThreeCenters.Fresh

variable {m e N : ℕ} {A : ℝ} {V : Crowd} {C : Panel} {xs ys : List Site}

def grow (V : Crowd) (xs : List Site) := xs.foldl push V

def weight {α : Type} (P : α → Prop) : List α → ℕ
  | [] => 0
  | x :: l => mark (P x) + weight P l

@[simp] theorem weight_append {α : Type} (P : α → Prop) (xs ys : List α) :
    weight P (xs ++ ys) = weight P xs + weight P ys := by
  induction xs <;> simp_all [weight, Nat.add_assoc]

theorem weight_zero {α : Type} {P : α → Prop} {l : List α}
    (h : ∀ x ∈ l, ¬ P x) : weight P l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [weight, mark_zero (h a (by simp)), ih (fun x hx => h x (by simp [hx])),Nat.zero_add]

theorem weight_le {α : Type} (P : α → Prop) (l : List α) :
    weight P l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [weight,List.length_cons]
    have := mark_le (P a)
    omega

def good (m e : ℕ) (xs : List Site) := ∀ x ∈ xs, entry m e x

@[simp] theorem good_cons (x : Site) (xs : List Site) :
    good m e (x::xs) ↔ entry m e x ∧ good m e xs := by simp [good]

@[simp] theorem good_append : good m e (xs ++ ys) ↔ good m e xs ∧ good m e ys := by
  simp [good, or_imp,forall_and]

@[simp] theorem good_nil : good m e [] := by simp [good]

@[simp] theorem grow_cons (x : Site) (xs : List Site) :
    grow V (x :: xs) = grow (push V x) xs := rfl

@[simp] theorem grow_append : grow V (xs ++ ys) = grow (Fresh.grow V xs) ys := by
  simp [grow]

theorem regular.many (h : regular m e V) (hx : good m e xs) :
    regular m e (Fresh.grow V xs) := by
  induction xs generalizing V with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨a,b⟩ := good_cons x l |>.mp hx
    exact ih (h.grow a) b

theorem regular.size (h : regular m e V) (hx : good m e xs) :
    (Fresh.grow V xs).card = V.card + xs.length := by
  induction xs generalizing V with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,b⟩ := good_cons x l |>.mp hx
    rw [grow_cons, ih (h.grow a) b,h.inc,List.length_cons]; omega

theorem regular.total (h : regular m e V) (hx : good m e xs) (P : Site → Prop) :
    tally (Fresh.grow V xs) P = tally V P + weight P xs := by
  induction xs generalizing V with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,b⟩ := good_cons x l |>.mp hx
    rw [grow_cons, ih (h.grow a) b,h.add,weight,Nat.add_assoc]

theorem quota_between {n q : ℕ}
    (lo : (e+3)*q < n) (hi : n ≤ (e+3)*(q+1)) :
    quota e n = q+1 := by
  unfold quota
  apply Nat.div_eq_of_lt_le
  all_goals simp only [Nat.mul_succ, Nat.succ_mul,Nat.mul_comm q] at *; omega

theorem quota_exact {n q : ℕ} (hn : n = (e+3)*q) : quota e n = q := by
  unfold quota
  apply Nat.div_eq_of_lt_le
  all_goals simp only [Nat.mul_succ, Nat.succ_mul,Nat.mul_comm q] at *; omega

def calm (m q : ℕ) (C : Panel) (V : Crowd) (xs : List Site) (e : ℕ) :=
  ∀ y, allowed m e y → ∀ x ∈ xs, prefers m C y x →
    support m C y V + weight (prefers m C y) xs < q

theorem safe.run (s : safe m e N A V C) (hx : good m e xs)
    (space : V.card + xs.length ≤ N) {q : ℕ}
    (lo : (e+3)*q ≤ V.card) (hi : V.card + xs.length ≤ (e+3)*(q+1))
    (hc : calm m (q+1) C V xs e) : safe m e N A (Fresh.grow V xs) C := by
  induction xs generalizing V with
  | nil => exact s
  | cons x l ih =>
    obtain ⟨a,b⟩ := good_cons x l |>.mp hx
    rw [List.length_cons] at space hi
    have next : safe m e N A (push V x) C := by
      apply s.stay a (by omega)
      intro y hy hp
      rw [quota_between (q:=q) (by omega) (by omega), support, s.1.add]
      have h := hc y hy x (by simp) hp
      rw [support, weight] at h
      omega
    apply ih next b
    · rw [s.1.inc]; omega
    · rw [s.1.inc]; omega
    · rw [s.1.inc]; omega
    intro y hy z hz hp
    have h := hc y hy z (by simp [hz]) hp
    rw [support,s.1.add,Nat.add_assoc]
    exact h

/-- A new resident of each extra component accompanies each triple. -/
def refill : ℕ → List Site
  | 0 => []
  | e+1 => .pin (e+1) :: refill e

@[simp] theorem refill_size (e : ℕ) : (refill e).length = e := by
  induction e <;> simp_all [refill]

@[simp] theorem refill_mem {x : Site} : x ∈ refill e ↔ ∃ i, 1 ≤ i ∧ i ≤ e ∧ x = .pin i := by
  induction e with
  | zero => simp [refill]
  | succ e ih =>
    rw [refill,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,h,k,rfl⟩)
      · exact ⟨e+1, by omega, le_rfl,rfl⟩
      · exact ⟨i,h,by omega,rfl⟩
    · rintro ⟨i,h,k,rfl⟩
      rcases k.eq_or_lt with a|a
      · exact Or.inl (congrArg Site.pin a)
      · exact Or.inr ⟨i,h,by omega,rfl⟩

@[simp] theorem refill_good : good m e (refill e) := by
  intro x h
  obtain ⟨i,_,hi,rfl⟩ := refill_mem.mp h
  exact hi

theorem selected {y z : Site} (hz : z ∈ C) : ¬ prefers m C y z := by
  intro h
  have := h z hz
  simp [baseDist] at this

def filled (e : ℕ) (C : Panel) := ∀ i, 1 ≤ i → i ≤ e → Site.pin i ∈ C

theorem safe.triple {q : ℕ} (s : safe m e N A V C) (hC : filled e C)
    (sz : V.card = (e+3)*q) (room : (e+3)*(q+1) ≤ N)
    (hx : good m e xs) (len : xs.length ≤ 3) (hc : calm m (q+1) C V xs e) :
    safe m e N A (grow V (refill e ++ xs)) C := by
  have size : V.card + (refill e ++ xs).length ≤ (e+3)*(q+1) := by
    rw [sz,List.length_append,refill_size,Nat.mul_succ]; omega
  apply s.run (good_append.mpr ⟨refill_good,hx⟩) (size.trans room) sz.ge size
  intro y hy x h hp
  have none : ∀ z ∈ refill e, ¬prefers m C y z := by
    intro z hz
    obtain ⟨i,lo,hi,rfl⟩ := refill_mem.mp hz
    exact selected (hC i lo hi)
  rw [weight_append, weight_zero none,Nat.zero_add]
  exact hc y hy x ((List.mem_append.mp h).resolve_left (fun a => none x a hp)) hp

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.grow
#print axioms ThreeCenters.Fresh.weight
#print axioms ThreeCenters.Fresh.weight_append
#print axioms ThreeCenters.Fresh.weight_zero
#print axioms ThreeCenters.Fresh.weight_le
#print axioms ThreeCenters.Fresh.good
#print axioms ThreeCenters.Fresh.good_cons
#print axioms ThreeCenters.Fresh.good_append
#print axioms ThreeCenters.Fresh.good_nil
#print axioms ThreeCenters.Fresh.grow_cons
#print axioms ThreeCenters.Fresh.grow_append
#print axioms ThreeCenters.Fresh.regular.many
#print axioms ThreeCenters.Fresh.regular.size
#print axioms ThreeCenters.Fresh.regular.total
#print axioms ThreeCenters.Fresh.quota_between
#print axioms ThreeCenters.Fresh.quota_exact
#print axioms ThreeCenters.Fresh.calm
#print axioms ThreeCenters.Fresh.safe.run
#print axioms ThreeCenters.Fresh.refill
#print axioms ThreeCenters.Fresh.refill_size
#print axioms ThreeCenters.Fresh.refill_mem
#print axioms ThreeCenters.Fresh.refill_good
#print axioms ThreeCenters.Fresh.selected
#print axioms ThreeCenters.Fresh.filled
#print axioms ThreeCenters.Fresh.safe.triple
