import NcFloorBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

scoped notation "Inset" => (fun (Q : Type) {U : Type} (A : Sq U) =>
  Matrix.fromBlocks A 0 0 (0 : Sq Q))
scoped notation "PullU" => (fun {U Q : Type} [DecidableEq U] [Fintype Q] (h : U)
    (A : Sq (U ⊕ Q)) =>
  Matrix.submatrix A Sum.inl Sum.inl +
    Matrix.trace (Matrix.submatrix A Sum.inr Sum.inr) • Matrix.single h h (1 : ℂ))
scoped notation "MixU" => (fun (U : Type) [Fintype U] [DecidableEq U] =>
  (Fintype.card U : ℝ)⁻¹ • (1 : Sq U))
scoped notation "LiftU" => (fun {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q]
    (h : U) (C : Sq U →ₗ[ℂ] Sq U) (A : Sq (U ⊕ Q)) =>
    Inset Q (C (PullU h A)) + Matrix.trace (C (MixU U)) • (A - Inset Q (PullU h A)))

omit [DecidableEq Q] [Fintype U] [DecidableEq U] [Fintype Q] in
theorem inset_add (Q : Type) (A B : Sq U) :
    Inset Q (A + B) = Inset Q A + Inset Q B := by
  rw [fromBlocks_add]
  simp

omit [DecidableEq Q] [Fintype U] [DecidableEq U] [Fintype Q] in
theorem inset_smul (Q : Type) (z : ℂ) (A : Sq U) :
    Inset Q (z • A) = z • Inset Q A := by
  rw [fromBlocks_smul]
  simp

omit [DecidableEq Q] [Fintype U] in
theorem pull_add (h : U) (A B : Sq (U ⊕ Q)) :
    PullU h (A+B) = PullU h A + PullU h B := by
  simp only [submatrix_add,Pi.add_apply,trace_add,add_smul]
  abel

omit [DecidableEq Q] [Fintype U] in
theorem pull_smul (h : U) (z : ℂ) (A : Sq (U ⊕ Q)) :
    PullU h (z • A) = z • PullU h A := by
  simp only [submatrix_smul,Pi.smul_apply,trace_smul,smul_add,smul_eq_mul,mul_smul]

omit [DecidableEq Q] in
theorem lift_add (h : U) (C : Sq U →ₗ[ℂ] Sq U) (A B : Sq (U ⊕ Q)) :
    LiftU h C (A+B) = LiftU h C A + LiftU h C B := by
  simp only [pull_add,map_add,inset_add,smul_sub,smul_add]
  abel

omit [DecidableEq Q] in
theorem lift_smul (h : U) (C : Sq U →ₗ[ℂ] Sq U) (z : ℂ) (A : Sq (U ⊕ Q)) :
    LiftU h C (z • A) = z • LiftU h C A := by
  simp only [pull_smul,map_smul,inset_smul,← smul_sub]
  rw [smul_add z,smul_comm z (C (MixU U)).trace]

scoped notation "LiftMap" => (fun {U : Type} (Q : Type) [Fintype U] [DecidableEq U]
    [Fintype Q] (h : U) (C : Sq U →ₗ[ℂ] Sq U) =>
  (LinearMap.mk (AddHom.mk (LiftU h C) (lift_add h C)) (lift_smul h C) :
    Sq (U ⊕ Q) →ₗ[ℂ] Sq (U ⊕ Q)))

end NoncommutingTargetRates
