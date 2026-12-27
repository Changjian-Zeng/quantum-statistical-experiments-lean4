import NcFloorChannel

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q I O R : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

scoped notation "ResetTrace" => (fun (I : Type) [Fintype I] {O : Type} (Z : Sq O) =>
  LinearMap.smulRight (Matrix.traceLinearMap I ℂ ℂ) Z)

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem reset_apply (Z : Sq O) (A : Sq I) : ResetTrace I Z A = A.trace • Z := rfl

omit [Fintype O] [DecidableEq O] in
theorem reset_choi (I : Type) [Fintype I] [DecidableEq I] (Z : Sq O) :
    choiOnPairs (ResetTrace I Z) = (1 : Sq I) ⊗ₖ Z := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change ResetTrace I Z (single a b 1) x y = _
  rw [reset_apply,floor_one_trace,Matrix.smul_apply,smul_eq_mul]
  rfl

omit [Fintype O] [DecidableEq O] in
theorem reset_choi_add (T : Sq I →ₗ[ℂ] Sq O) (Z : Sq O) :
    choiOnPairs (T + ResetTrace I Z) = choiOnPairs T + (1 : Sq I) ⊗ₖ Z := by
  rw [← reset_choi]
  rfl

omit [Fintype I] [Fintype O] [DecidableEq O] in
theorem reset_tensor_mono (I : Type) [DecidableEq I] {A B : Sq O} (h : A ≤ B) :
    (1 : Sq I) ⊗ₖ A ≤ (1 : Sq I) ⊗ₖ B := by
  have he : (1:Sq I) ⊗ₖ (B-A) = (1:Sq I) ⊗ₖ B - (1:Sq I) ⊗ₖ A := by
    ext x y
    simp only [kroneckerMap_apply,Matrix.sub_apply,mul_sub]
  have hh := (PosSemidef.one (n := I) (R := ℂ)).kronecker
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  rw [he] at hh
  exact sub_nonneg.mp hh.nonneg

theorem reset_choi_norm (I : Type) [Fintype I] [DecidableEq I] (Z : Sq O) :
    ‖choiOnPairs (ResetTrace I Z)‖ ≤ ‖Z‖ := by
  have hh := reset_tensor_mono I ((floor_order_norm Z (norm_nonneg Z)).mp le_rfl)
  rw [kronecker_smul,one_kronecker_one] at hh
  rw [reset_choi,floor_order_norm _ (norm_nonneg Z),conjTranspose_kronecker,
    conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  exact hh

omit [DecidableEq I] [DecidableEq O] in
theorem reset_tp (T : Sq I →ₗ[ℂ] Sq O) (Z : Sq O)
    (ht : ∀ A, (T A).trace = A.trace) (hz : Z.trace = 0) :
    ∀ A, ((T + ResetTrace I Z) A).trace = A.trace := by
  intro A
  rw [LinearMap.add_apply,trace_add,ht,reset_apply,trace_smul,hz,smul_zero,add_zero]

end NoncommutingTargetRates
