import FlagOverlap

noncomputable section
namespace AuxiliaryRadius
open Matrix Real BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1000000

variable {J I : Type} [Fintype J] [Fintype I] {p l : J → ℝ}

def partition (p l : J → ℝ) : ℝ := ∑ j, p j * exp (l j/2)
def row (p l : J → ℝ) (j : J) := p j * exp (l j/2) / partition p l

theorem partition_pos (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (l : J → ℝ) :
    0 < partition p l := by
  have e : ∃ j, 0 < p j := by
    by_contra! hn
    have z : p = 0 := funext fun j => le_antisymm (hn j) (hp j)
    simp [z] at h
  obtain ⟨j,hj⟩ := e
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (exp_pos _).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (exp_pos _)⟩

theorem partition_reflect (σ : Equiv.Perm J) (w : ∀ j, p (σ j) = p j)
    (e : ∀ j, l (σ j) = -l j) : partition p (-l) = partition p l := by
  unfold partition
  rw [← Equiv.sum_comp σ (fun j => p j * exp (l j/2))]
  simp only [w,e,Pi.neg_apply]

theorem row_nonneg (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (l : J → ℝ) (j : J) :
    0 ≤ row p l j :=
  div_nonneg (mul_nonneg (hp j) (exp_pos _).le) (partition_pos hp h l).le

theorem row_sum (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (l : J → ℝ) :
    ∑ j, row p l j = 1 := by
  unfold row
  rw [← Finset.sum_div]
  exact div_self (partition_pos hp h l).ne'

def errorSum (P Q : I → ℝ) (b : ℝ) := ∑ i, min (P i) (exp b * Q i)
def attach (P : I → ℝ) (R : J → ℝ) (ij : I × J) := P ij.1 * R ij.2

theorem row_balance (e : partition p (-l) = partition p l) (b : ℝ) (j : J) :
    exp b * row p (-l) j = row p l j * exp (b-l j) := by
  rw [row,row,Pi.neg_apply,e]
  calc
    _ = p j * (exp b * exp (-l j/2)) / partition p l := by ring
    _ = p j * (exp (l j/2) * exp (b-l j)) / partition p l := by
      rw [← exp_add,← exp_add,show b + -l j/2 = l j/2 + (b-l j) by ring]
    _ = _ := by ring

theorem row_half (p l : J → ℝ) (b : ℝ) (j : J) :
    row p l j * exp ((b-l j)/2) = p j * exp (b/2) / partition p l := by
  rw [row,div_mul_eq_mul_div,mul_assoc,← exp_add,show l j/2 + (b-l j)/2 = b/2 by ring]

theorem threshold (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1)
    (e : partition p (-l) = partition p l) (P Q : I → ℝ) (b : ℝ) :
    errorSum (attach P (row p l)) (attach Q (row p (-l))) b =
      ∑ j, row p l j * errorSum P Q (b-l j) := by
  unfold errorSum
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [attach]
  rw [mul_min_of_nonneg _ _ (row_nonneg hp h l j),mul_comm (P i),mul_left_comm (exp b),
    row_balance e]
  congr 1
  ring

variable [DecidableEq J]

def diagonalState (w : J → ℝ) : Matrix J J ℂ := diagonal fun j => (w j : ℂ)

theorem row_state (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (l : J → ℝ) :
    IsQuantumState (diagonalState (row p l)) := by
  constructor
  · exact PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (row_nonneg hp h l j)
  rw [diagonalState,trace_diagonal,← Complex.ofReal_sum,row_sum hp h,Complex.ofReal_one]

theorem state_sqrt {w : J → ℝ} (h : ∀ j, 0 ≤ w j) :
    CFC.sqrt (diagonalState w) = diagonalState (fun j => √(w j)) := by
  have g {v : J → ℝ} (e : ∀ j, 0 ≤ v j) : 0 ≤ diagonalState v :=
    (PosSemidef.diagonal (fun j => Complex.zero_le_real.mpr (e j))).nonneg
  apply (CFC.sqrt_eq_iff _ _ (g h) (g (fun _ => sqrt_nonneg _))).mpr
  rw [diagonalState,diagonal_mul_diagonal,diagonalState]
  congr 1
  funext j
  rw [← Complex.ofReal_mul,← sq,sq_sqrt (h j)]

theorem state_overlap {w v : J → ℝ} (h : ∀ j, 0 ≤ w j) (g : ∀ j, 0 ≤ v j) :
    rootFidelity (diagonalState w) (diagonalState v) = ∑ j, √(w j*v j) := by
  have e : diagonalState (fun j => √(w j)) * diagonalState v * diagonalState (fun j => √(w j)) =
      diagonalState (fun j => w j * v j) := by
    simp only [diagonalState,diagonal_mul_diagonal]
    congr 1
    funext j
    rw [mul_right_comm,← Complex.ofReal_mul,← sq,sq_sqrt (h j),Complex.ofReal_mul]
  rw [rootFidelity,state_sqrt h,e,state_sqrt (fun j => mul_nonneg (h j) (g j)),
    diagonalState,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]

theorem row_fidelity (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1)
    (e : partition p (-l) = partition p l) :
    rootFidelity (diagonalState (row p l)) (diagonalState (row p (-l))) = 1/partition p l := by
  have g (j : J) : √(row p l j * row p (-l) j) = p j / partition p l := by
    have t : row p l j * row p (-l) j = (p j / partition p l)^2 := by
      rw [row,row,Pi.neg_apply,e,div_mul_div_comm,mul_mul_mul_comm,← exp_add,
        show l j/2 + -l j/2 = 0 by ring,exp_zero]
      ring
    rw [t,sqrt_sq (div_nonneg (hp j) (partition_pos hp h l).le)]
  rw [state_overlap (row_nonneg hp h l) (row_nonneg hp h (-l))]
  simp only [g,← Finset.sum_div,h]

theorem fidelity_bound {A : ℝ} {n : ℕ} (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1)
    (e : partition p (-l) = partition p l)
    (b : ∀ j, 0 < p j → |l j| ≤ A*√(n:ℝ)+1) :
    -log (rootFidelity (diagonalState (row p l)) (diagonalState (row p (-l)))) ≤
      A*√(n:ℝ)/2+1/2 := by
  have fit : partition p l ≤ exp (A*√(n:ℝ)/2+1/2) := by
    calc
      _ ≤ ∑ j, p j * exp (A*√(n:ℝ)/2+1/2) := by
        apply Finset.sum_le_sum
        intro j _
        rcases (hp j).eq_or_lt with z|u
        · simp [← z]
        apply mul_le_mul_of_nonneg_left _ (hp j)
        rw [exp_le_exp]
        linarith [(abs_le.mp (b j u)).2]
      _ = _ := by rw [← Finset.sum_mul,h,one_mul]
  rw [row_fidelity hp h e,one_div,log_inv,neg_neg]
  exact (log_le_log (partition_pos hp h _) fit).trans_eq (log_exp _)

def nearest (x : ℝ) : ℤ := if x < 0 then -⌊-x+1/2⌋ else ⌊x+1/2⌋

theorem nearest_neg (x : ℝ) : nearest (-x) = -nearest x := by
  rcases lt_trichotomy x 0 with u|u|u
  · simp [nearest,u,show ¬ -x < 0 by linarith]
  · subst x
    norm_num [nearest]
  · simp [nearest,u.not_gt,show -x < 0 by linarith]

theorem nearest_error (x : ℝ) : |(nearest x:ℝ)-x| ≤ 1/2 := by
  unfold nearest
  split
  · rw [Int.cast_neg,abs_le]
    constructor <;> linarith [Int.floor_le (-x+1/2),Int.lt_floor_add_one (-x+1/2)]
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

def lattice (y : J → ℝ) (n : ℕ) (j : J) : ℝ := (nearest (y j * √(n:ℝ)) : ℝ)

omit [Fintype J] [DecidableEq J] in
theorem lattice_neg {y : J → ℝ} (σ : Equiv.Perm J) (e : ∀ j, y (σ j) = -y j)
    (n : ℕ) (j : J) : lattice y n (σ j) = -lattice y n j := by
  rw [lattice,lattice,e,neg_mul,nearest_neg,Int.cast_neg]

omit [Fintype J] [DecidableEq J] in
theorem lattice_bound {y : J → ℝ} {A : ℝ} {j : J} (h : |y j| ≤ A) (n : ℕ) :
    |lattice y n j| ≤ A*√(n:ℝ)+1 := by
  have b := nearest_error (y j * √(n:ℝ))
  have g : |y j * √(n:ℝ)| ≤ A*√(n:ℝ) := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
  unfold lattice
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp g,abs_le.mp b])

/-- One symmetric finite alphabet works at every real threshold. -/
theorem rounded_pair {y : J → ℝ} {A : ℝ}
    (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (σ : Equiv.Perm J)
    (w : ∀ j, p (σ j) = p j) (e : ∀ j, y (σ j) = -y j)
    (b : ∀ j, 0 < p j → |y j| ≤ A) (n : ℕ) :
    let l := lattice y n
    let R := row p l
    let S := row p (-l)
    partition p (-l) = partition p l ∧ 0 < partition p l ∧
    IsQuantumState (diagonalState R) ∧ IsQuantumState (diagonalState S) ∧
    rootFidelity (diagonalState R) (diagonalState S) = 1/partition p l ∧
    -log (rootFidelity (diagonalState R) (diagonalState S)) ≤ A*√(n:ℝ)/2+1/2 ∧
    (∀ j, ∃ z : ℤ, l j = (z:ℝ) ∧ |l j-y j*√(n:ℝ)| ≤ 1/2) ∧
    (∀ (t : ℝ) (j : J), R j * exp ((t-l j)/2) = p j * exp (t/2) / partition p l) ∧
    (∀ (K : Type) [Fintype K] (P Q : K → ℝ) (t : ℝ),
      errorSum (attach P R) (attach Q S) t =
        ∑ j, R j * errorSum P Q (t-l j)) := by
  have a := partition_reflect σ w (lattice_neg σ e n)
  exact ⟨a,partition_pos hp h _,row_state hp h _,row_state hp h _,
    row_fidelity hp h a,fidelity_bound hp h a (fun j hj => lattice_bound (b j hj) n),
    fun j => ⟨_,rfl,nearest_error _⟩,row_half _ _,fun _ _ => threshold hp h a⟩

theorem row_overlap_pos (hp : ∀ j, 0 ≤ p j) (h : ∑ j, p j = 1) (l u : J → ℝ) :
    0 < (diagonalState (row p l) * diagonalState (row p u)).trace.re := by
  have pos : ∃ j, 0 < p j := by
    by_contra! hn
    have z : p = 0 := funext fun j => le_antisymm (hn j) (hp j)
    simp [z] at h
  obtain ⟨j,hj⟩ := pos
  have g (x : J → ℝ) : 0 < row p x j :=
    div_pos (mul_pos hj (exp_pos _)) (partition_pos hp h _)
  simp only [diagonalState,diagonal_mul_diagonal,trace_diagonal,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.ofReal_re]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (row_nonneg hp h l i) (row_nonneg hp h u i))
    ⟨j,Finset.mem_univ _,mul_pos (g l) (g u)⟩

theorem two_labels (t : ℝ) :
    rootFidelity (diagonalState (FlagCriteria.bias t)) (diagonalState (FlagCriteria.bias (-t))) =
      2 / (exp t + exp (-t)) := FlagCriteria.bias_overlap t

end AuxiliaryRadius
