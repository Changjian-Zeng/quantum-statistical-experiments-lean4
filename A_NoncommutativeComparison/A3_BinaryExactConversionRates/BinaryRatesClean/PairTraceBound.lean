import TraceNorm

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert RegularBridge
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {M N : Sq D} {P Q : Sq E}

theorem pair_trace_bound {K : Type*} [Fintype K] (m : M.PosDef) (n : N.PosDef)
    (p : P.PosDef) (q : Q.PosDef) (J : K → Matrix E D ℂ)
    (e : ∑ k, (J k)ᴴ * J k = 1)
    (a : ∀ k, J k * M * (J k)ᴴ ≤ P) (b : ∀ k, J k * N * (J k)ᴴ ≤ Q)
    {s : ℝ} (r : 0 < s) :
    (massPower (CFC.sqrt M * N * CFC.sqrt M) s).trace.re ≤
      (Fintype.card D : ℝ) * ((Fintype.card K : ℝ) ^ 2) ^ s *
        (massPower (CFC.sqrt P * Q * CFC.sqrt P) s).trace.re := by
  have c := pair_bound m n p q J e a b
  have t := Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) c 2) r.le
  rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _)] at t
  apply (sandwich_norm m n r).2.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact t.trans (mul_le_mul_of_nonneg_left (sandwich_norm p q r).1
    (Real.rpow_nonneg (sq_nonneg _) _))

end ArcOrder
#print axioms ArcOrder.pair_trace_bound
