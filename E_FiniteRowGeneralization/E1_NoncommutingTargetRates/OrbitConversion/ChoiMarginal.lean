import ChoiEquations

/-! Trace tests for the common Choi constraints, with input coordinates first. -/

namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J} {C : Sq (I × J)}

omit [DecidableEq I] in
theorem choi_input_trace (D : Sq I) (C : Sq (I × J)) :
    ((D ⊗ₖ (1 : Sq J)) * C).trace =
      (D * Matrix.of (fun a b => ∑ j, C (a,j) (b,j))).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq I] [DecidableEq J] in
theorem choi_output_trace (A : Sq I) (H : Sq J) (C : Sq (I × J)) :
    ((Aᵀ ⊗ₖ H) * C).trace = (H * linearOfChoi C A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, transpose_apply]
  change _ = ∑ j, ∑ k, H j k * ∑ b, ∑ a, A b a * C (b,k) (a,j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I))
    (t := (Finset.univ : Finset J))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq J] in
theorem choi_row_trace (h : ChoiRows X Y C) (i : ι) (H : Sq J) :
    (((X i)ᵀ ⊗ₖ H) * C).trace = (H * Y i).trace := by
  have e : linearOfChoi C (X i) = Y i := Matrix.ext (h.2 i)
  rw [choi_output_trace, e]

variable [Fintype ι]

omit [DecidableEq I] in
/-- The trace pairing before imposing positivity or trace preservation. -/
theorem choi_marginal_pairing (X : ι → Sq I) (D : Sq I) (H : ι → Sq J) (C : Sq (I × J)) :
    ((D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i) * C).trace =
      (D * Matrix.of (fun a b => ∑ j, C (a,j) (b,j))).trace +
        ∑ i, (H i * linearOfChoi C (X i)).trace := by
  rw [Matrix.add_mul, trace_add, choi_input_trace, Finset.sum_mul, trace_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => choi_output_trace (X i) (H i) C)

/-- Contract the marginal and all row equations against arbitrary test matrices. -/
theorem choi_marginal_trace (h : ChoiRows X Y C) (D : Sq I) (H : ι → Sq J) :
    ((D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i) * C).trace =
      D.trace + ∑ i, (H i * Y i).trace := by
  have hm : Matrix.of (fun a b => ∑ j, C (a,j) (b,j)) = (1 : Sq I) := by
    ext a b
    rw [of_apply, h.1, Matrix.one_apply]
  have he (i : ι) : linearOfChoi C (X i) = Y i := Matrix.ext (h.2 i)
  rw [choi_marginal_pairing, hm, Matrix.mul_one]
  simp only [he]

open scoped Matrix.Norms.L2Operator in
theorem choi_marginal_nonneg (hc : C.PosSemidef) (h : ChoiRows X Y C)
    (D : Sq I) (H : ι → Sq J)
    (hp : (D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i).PosSemidef) :
    0 ≤ D.trace + ∑ i, (H i * Y i).trace := by
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  rw [Matrix.star_eq_conjTranspose] at hV
  rw [← choi_marginal_trace h D H, hV, ← Matrix.mul_assoc, trace_mul_cycle]
  exact (hp.mul_mul_conjTranspose_same V).trace_nonneg

/-- Every exact channel satisfies every positive trace test. -/
theorem exact_marginal_nonneg (e : Exact X Y) (D : Sq I) (H : ι → Sq J)
    (hp : (D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i).PosSemidef) :
    0 ≤ D.trace + ∑ i, (H i * Y i).trace := by
  obtain ⟨C,hc,h⟩ := (exact_choi_rows X Y).mp e
  exact choi_marginal_nonneg hc h D H hp

end QuantumCommon
