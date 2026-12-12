import WordGlobal

namespace WordsLower

def block (d K j n : ℕ) := stage d (cost K) (pp K j n) (qq K j n)

def edge (d K : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => edge d K j + (block d K j (K*edge d K j+(j+1))).length

def count (d K j : ℕ) := K*edge d K j + (j+1)
def first (d K j : ℕ) := pp K j (count d K j)
def second (d K j : ℕ) := qq K j (count d K j)

theorem edge_eq (d K j : ℕ) :
    (accum (family d (cost K) (first d K) (second d K)) j).length = edge d K j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [accum,List.length_append,ih,edge]; rfl

theorem edge_growth {K : ℕ} (hk : 0 < K) (d j : ℕ) :
    edge d K j + K*edge d K j + (j+1) ≤ edge d K (j+1) := by
  let n := count d K j
  have e := (chunk_limits hk d 0 j n).2.2
  have h1 : n ≤ n*cost K := by simpa using Nat.mul_le_mul_left n (cost_pos hk)
  have h2 : n*cost K ≤ K*(n*cost K) := by simpa using Nat.mul_le_mul_right (n*cost K) hk
  have h : n ≤ (block d K j n).length := by
    have app : chunk d (cost K) 0 (pp K j n ++ qq K j n) =
        chunk d (cost K) 0 (pp K j n) ++ chunk d (cost K) 0 (qq K j n) := by simp [chunk]
    simp only [block,stage,lap,app,List.length_append]
    omega
  rw [edge]
  exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left h _)

def loss (d : ℕ) := (3*parts d)*(3*parts d)*16

theorem source_upper {d K : ℕ} (hd : 0 < d) (hk : 0 < K) :
    Source d (cost K) K (loss d) (first d K) (second d K) := by
  intro w hw
  apply affine_upper hk
  have hc : 0 < parts d := by unfold parts; omega
  apply affine_of_merge (H:=cap K) hk (Nat.mul_pos (show 0 < 3 by decide) hc)
  apply merge hk hc (show edge d K 0 = 0 by rfl) (edge_growth hk d)
  intro j
  have a := hw (j+1)
  rw [accum] at a
  have b := a.split.2
  rw [Nat.zero_add, edge_eq] at b
  exact stage_zone (j:=j) (n:=count d K j) hd hk b

theorem lower {d : ℕ} (hd : 0 < d) : Goal d := by
  apply lower_of_source (C:=loss d) hd
  intro K h
  have hk : 0 < K := by omega
  exact ⟨cost K,first d K,second d K,cost_pos hk,
    load_any hd hk (count d K) (fun j => by unfold count; omega),source_upper hd hk⟩

#print axioms source_upper
#print axioms lower

end WordsLower
