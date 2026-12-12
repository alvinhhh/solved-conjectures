import StarGame
namespace Reduction
open StarPlay

def moves (N : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | x::L =>
    (((List.range x).filter (fun y => decide (x ≤ y+N))).map (fun y => y::L)) ++
      (moves N L).map (fun B => x::B)

theorem mem_moves {N A B} : B ∈ moves N A ↔ Cuts N A B := by
  induction A generalizing B with
  | nil => simp [moves]
  | cons x L ih =>
    rw [moves,cuts_cons]
    simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,ih]
    simp [and_assoc,eq_comm]

def colors (N : ℕ) (f : List ℕ → ℕ) (A : List ℕ) :=
  (moves N A).map f ++
  (((List.range (top A+1)).filter (fun r => decide (A.sum+1 ≤ r+N))).map (fun r => r%(N+1)))

def check (N : ℕ) (f : List ℕ → ℕ) (A : List ℕ) :=
  let S := colors N f A
  !(S.contains (f A)) && (List.range (f A)).all (fun i => S.contains i)

theorem checked {N f A} (q : check N f A = true)
    (ih : ∀ B, Cuts N A B → v N B = f B) : v N A = f A := by
  have e : ∀ i, i ∈ colors N f A ↔ options N A i := by
    intro i
    simp only [colors,List.mem_append,List.mem_map,mem_moves,List.mem_filter,
      List.mem_range,decide_eq_true_eq,options,Center,Nat.lt_succ_iff,and_assoc]
    apply or_congr_left
    exact exists_congr fun B => and_congr_right fun h => by rw [ih B h]
  apply (mex_v N A).unique
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    List.all_eq_true,List.mem_range,List.contains_iff_mem,e] at q
  exact ⟨fun t => q.1 (List.contains_iff_mem.mpr ((e _).mpr t)),q.2⟩

def positive (L : List ℕ) := L.filter (fun x => decide (x ≠ 0))

theorem drop_zero (N : ℕ) (A L : List ℕ) : v N (A ++ L) = v N (A ++ positive L) := by
  induction L generalizing A with
  | nil => rfl
  | cons x L ih =>
    cases x with
    | zero =>
      rw [perm_v N List.perm_middle,zero_v,ih]
      rfl
    | succ x =>
      simpa [positive] using ih (A ++ [x+1])

theorem sum_positive (L : List ℕ) : (positive L).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons x L ih => cases x <;> simp [positive] at * <;> assumption

theorem pos_positive (L : List ℕ) : 0 ∉ positive L := by simp [positive]

def up : List ℕ → List ℕ
  | [] => []
  | a::L => (a+1)::L

def comps : ℕ → List (List ℕ)
  | 0 => [[]]
  | b+1 => (comps b).map (fun L => 1::L) ++ (comps b).map up

theorem mem_comps {L : List ℕ} {b : ℕ} (h : L.sum ≤ b) (z : 0 ∉ L) : L ∈ comps b := by
  induction b generalizing L with
  | zero =>
    cases L with
    | nil => simp [comps]
    | cons x L => simp at h z; omega
  | succ b ih =>
    rw [comps,List.mem_append,List.mem_map,List.mem_map]
    cases L with
    | nil => exact .inr ⟨[],ih (by simp) (by simp),rfl⟩
    | cons x L =>
      simp at z h
      match x with
      | 0 => simp at z
      | 1 => exact .inl ⟨L,ih (by omega) z.2,rfl⟩
      | x+2 => exact .inr ⟨(x+1)::L,ih (by simp; omega) (by simp [z.2]),rfl⟩

def pack : List ℕ → ℕ
  | [] => 0
  | 0::L => pack L
  | (x+1)::L => 2^x * (2*pack L + 1)

theorem pack_pos (L : List ℕ) : pack (positive L) = pack L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [positive,pack] at * <;> rw [ih]

def readVal (D : ℕ → ℕ) (bits : ℕ) : List ℕ → ℕ
  | x::y::L => D x / 16^(y*bits+pack L) % 16
  | _ => 0

def allRows (N a b s bits : ℕ) (D : ℕ → ℕ) :=
  (List.range (a+1)).all fun x => (List.range (b+1)).all fun y =>
    (comps s).all fun L => check N (readVal D bits) (x::y::L)

theorem table {N a b s bits D} (h : allRows N a b s bits D = true)
    (x y : ℕ) (L : List ℕ) (hx : x ≤ a) (hy : y ≤ b) (hl : L.sum ≤ s) :
    v N (x::y::L) = readVal D bits (x::y::L) := by
  simp only [allRows,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at h
  induction he : x+y+L.sum using Nat.strongRecOn generalizing x y L with
  | ind n ih =>
    have ep : v N (x::y::L) = v N (x::y::positive L) := drop_zero _ [x,y] L
    have er : readVal D bits (x::y::L) = readVal D bits (x::y::positive L) := by
      simp only [readVal,pack_pos]
    rw [ep,er]
    apply checked (h x hx y hy _ (mem_comps (by rw [sum_positive]; exact hl) (pos_positive _)))
    intro B c
    have eq := sum_positive L
    rw [cuts_cons] at c
    rcases c with ⟨t,lt,_,rfl⟩|⟨C,c,rfl⟩
    · exact ih _ (by omega) t y (positive L) (by omega) hy (by omega) rfl
    rw [cuts_cons] at c
    rcases c with ⟨t,lt,_,rfl⟩|⟨C,c,rfl⟩
    · exact ih _ (by omega) x t (positive L) hx (by omega) (by omega) rfl
    have := c.lt
    exact ih _ (by omega) x y C hx hy (by omega) rfl

def compareRows (N a bits : ℕ) (D : ℕ → ℕ) :=
  (List.range (a+1)).all fun x => (List.range (a+1)).all fun y =>
    (comps (N-1)).all fun L =>
      readVal D bits (x::y::L) == readVal D bits (x%(N+1)::y%(N+1)::L)

theorem small_table {N a bits D} (h : allRows N a a (N-1) bits D = true)
    (c : compareRows N a bits D = true)
    (x y : ℕ) (L : List ℕ) (hx : x ≤ a) (hy : y ≤ a) (hl : L.sum < N) :
    v N (x::y::L) = v N (red N (x::y::L)) := by
  have e : red N L = L := by
    clear c
    induction L with
    | nil => rfl
    | cons z L ih =>
      simp at hl
      change z%(N+1)::red N L = _
      rw [Nat.mod_eq_of_lt (by omega),ih (by omega)]
  change _ = v N (x%(N+1)::y%(N+1)::red N L)
  rw [e,table h _ _ _ hx hy (by omega),
      table h _ _ _ (le_trans (Nat.mod_le _ _) hx) (le_trans (Nat.mod_le _ _) hy) (by omega)]
  simp only [compareRows,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,beq_iff_eq] at c
  have m := c x hx y hy _ (mem_comps (by rw [sum_positive]; omega) (pos_positive L))
  simpa only [readVal,pack_pos] using m

end Reduction
