import SpliceProfile

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

structure Column (J I : Type) where
  up : J → ℕ → Matrix I I ℂ
  down : J → ℕ → Matrix I I ℂ

def draw (m : J → ℕ) (w : ℕ → ℝ) (A : Column J O) (j k : Fin (n+1)) :=
  ∑ i, transport w (m i) (A.up i) (A.down i) j k

def tilt (a : ℕ → ℝ) (h : ℝ) (i : ℕ) := a i * exp (i*h)

def Table (X Y : Matrix I I ℂ) (h : ℝ) (m : J → ℕ)
    (D : Column J I) (A B : Column J O) :=
  (∀ i k, Piece X Y (D.up i k) (A.up i k) (exp ((m i:ℝ)*h) • B.up i k)) ∧
  (∀ i k, Piece X Y (D.down i k) (A.down i k) (exp (-(m i:ℝ)*h) • B.down i k))

variable {h : ℝ} {a : ℕ → ℝ} {m : J → ℕ}
  {D : Column J I} {A W : Column J O}

theorem tilt_pos (ha : ∀ j, 0 < a j) (h : ℝ) : ∀ j, 0 < tilt a h j :=
  fun j => mul_pos (ha j) (exp_pos _)

theorem tilt_ratio (a : ℕ → ℝ) (h : ℝ) (j k : ℕ) :
    tilt a h k / tilt a h j = (a k/a j) * exp (((k:ℝ)-j)*h) := by
  rw [tilt,tilt,mul_div_mul_comm,sub_mul,exp_sub]

omit [DecidableEq I] [DecidableEq O] [Fintype J] [DecidableEq J] in
theorem Table.cell (t : Table X Y h m D A W) (ha : ∀ j, 0 < a j) (i : J)
    (j k : Fin (n+1)) :
    Piece X Y (transport a (m i) (D.up i) (D.down i) j k)
      (transport a (m i) (A.up i) (A.down i) j k)
      (transport (tilt a h) (m i) (W.up i) (W.down i) j k) := by
  simp only [transport,strand,smul_add,tilt_ratio]
  apply Piece.add
  · unfold forward
    by_cases e : j.val + m i = k.val
    · have b : (k.val : ℝ) - j.val = m i := by rw [← e,Nat.cast_add,add_sub_cancel_left]
      simp only [e,ite_true,b,mul_smul]
      exact (t.1 i k).smul (div_pos (ha k) (ha j)).le
    simp only [e,ite_false,smul_zero]
    exact Piece.zero
  unfold backward
  by_cases e : k.val + m i = j.val
  · have b : (k.val : ℝ) - j.val = -(m i:ℝ) := by rw [← e,Nat.cast_add]; ring
    simp only [e,ite_true,b,mul_smul]
    exact (t.2 i k).smul (div_pos (ha k) (ha j)).le
  simp only [e,ite_false,smul_zero]
  exact Piece.zero

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem Table.pieces (t : Table X Y h m D A W) (ha : ∀ j, 0 < a j)
    (j k : Fin (n+1)) :
    Piece X Y (draw m a D j k) (draw m a A j k) (draw m (tilt a h) W j k) :=
  Piece.sum (fun i => t.cell ha i j k)

def capacity (n : ℕ) (m : J → ℕ) (a : ℕ → ℝ) (D : Column J I) (j : ℕ) :=
  ∑ i, ((if j + m i ≤ n then (a (j + m i) / a j) • D.up i (j + m i) else 0) +
    (if m i ≤ j then (a (j - m i) / a j) • D.down i (j - m i) else 0))

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem row_eq (n : ℕ) (m : J → ℕ) (a : ℕ → ℝ) (D : Column J I) (j : Fin (n+1)) :
    ∑ k, draw m a D j k = capacity n m a D j := by
  unfold draw
  rw [Finset.sum_comm]
  simp only [transport_row,capacity]

end FlagSplice
