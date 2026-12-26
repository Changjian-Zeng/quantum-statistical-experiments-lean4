import NewtonData

noncomputable section
namespace SingleSign
open Matrix QCert BlockDiagMemory
open scoped Kronecker
set_option maxHeartbeats 1600000

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem diagonal_trace (x : D → ℝ) (n : ℕ) :
    ((diagonal (fun i => (x i : ℂ))) ^ n).trace = ∑ i, (x i : ℂ)^n := by
  rw [diagonal_pow, trace_diagonal]
  rfl

theorem blocks_trace (A : Sq D) (B : Sq F) (n : ℕ) :
    ((fromBlocks A 0 0 B) ^ n).trace = (A ^ n).trace + (B ^ n).trace := by
  have e : (fromBlocks A 0 0 B) ^ n = fromBlocks (A ^ n) 0 0 (B ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero]
      ext (i|i) (j|j) : 1 <;> simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, pow_succ, fromBlocks_multiply]
      simp
  rw [e, Matrix.trace, Fintype.sum_sum_type]
  rfl

theorem kron_trace (A : Sq D) (B : Sq F) (n : ℕ) :
    ((A ⊗ₖ B) ^ n).trace = (A ^ n).trace * (B ^ n).trace := by
  have e : (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
    | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, mul_kronecker_mul]
  rw [e, trace_kronecker]

theorem sum_trace (x : D → ℝ) (y : F → ℝ) (n : ℕ) :
    ((diagonal (fun i : D ⊕ F => ((Sum.elim x y i : ℝ) : ℂ))) ^ n).trace =
      ((diagonal (fun i => (x i : ℂ))) ^ n).trace +
      ((diagonal (fun j => (y j : ℂ))) ^ n).trace := by
  rw [diagonal_trace, diagonal_trace, diagonal_trace, Fintype.sum_sum_type]
  rfl

theorem product_trace (x : D → ℝ) (y : F → ℝ) (n : ℕ) :
    ((diagonal (fun p : D × F => ((x p.1 * y p.2 : ℝ) : ℂ))) ^ n).trace =
      ((diagonal (fun i => (x i : ℂ))) ^ n).trace *
      ((diagonal (fun j => (y j : ℂ))) ^ n).trace := by
  rw [← kron_trace, diagonal_kronecker_diagonal]
  simp only [Complex.ofReal_mul]

theorem scaled_trace {x : D → ℝ} {c : ℕ → ℂ}
    (h : ∀ n : ℕ, c (n+1) = ∑ i, (x i : ℂ)^(n+1)) (q : ℝ) (n : ℕ) :
    ((diagonal (fun i => ((q*x i : ℝ) : ℂ))) ^ (n+1)).trace = (q : ℂ)^(n+1)*c (n+1) := by
  rw [diagonal_trace, h, Finset.mul_sum]
  simp only [Complex.ofReal_mul, mul_pow]

end SingleSign
#print axioms SingleSign.diagonal_trace
#print axioms SingleSign.blocks_trace
#print axioms SingleSign.kron_trace
#print axioms SingleSign.sum_trace
#print axioms SingleSign.product_trace
#print axioms SingleSign.scaled_trace
