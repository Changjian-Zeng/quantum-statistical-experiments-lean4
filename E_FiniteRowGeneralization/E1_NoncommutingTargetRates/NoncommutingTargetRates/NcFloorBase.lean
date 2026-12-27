import Mathlib
import QuantumCommon.Choi

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

scoped notation "FloorP" => (fun (U Q : Type) [DecidableEq U] =>
  Matrix.fromBlocks (1 : Sq U) 0 0 (0 : Sq Q))
scoped notation "FloorH" => (fun (U Q : Type) [DecidableEq U] [DecidableEq Q] =>
  (1 : Sq (U ⊕ Q)) ⊗ₖ FloorP U Q)
scoped notation "FloorVec" => (fun {D : Type} (M : Sq D) (x : D × D) => M (Prod.snd x) (Prod.fst x))
scoped notation "FloorK" => (fun (U Q : Type) [DecidableEq U] [DecidableEq Q] [Fintype Q] =>
  (FloorH U Q + (Fintype.card Q : ℝ)⁻¹ • vecProj (FloorVec (1 - FloorP U Q)) :
    Sq ((U ⊕ Q) × (U ⊕ Q))))
scoped notation "FloorMu" => (fun (D : Type) [Fintype D] (γ : ℝ) =>
  γ / (2 * Fintype.card D * ((Fintype.card D:ℝ)+1)))
scoped notation "FloorTau" => (fun (U Q : Type) [DecidableEq U] [Fintype U] =>
  (Fintype.card U : ℝ)⁻¹ • FloorP U Q)
scoped notation "FloorMap" => (fun (U Q : Type) [DecidableEq U] [Fintype U] [Fintype Q] (γ : ℝ) =>
  (1-γ) • (LinearMap.id : Sq (U ⊕ Q) →ₗ[ℂ] Sq (U ⊕ Q)) +
    γ • LinearMap.smulRight (Matrix.traceLinearMap (U ⊕ Q) ℂ ℂ) (FloorTau U Q))

variable (U Q : Type) [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

omit [DecidableEq Q] in
theorem floor_map_apply (γ : ℝ) (A : Sq (U ⊕ Q)) :
    FloorMap U Q γ A = (1-γ) • A + γ • A.trace • FloorTau U Q := rfl

omit [Fintype U] [Fintype Q] [DecidableEq Q] in
theorem floor_p_adj : (FloorP U Q)ᴴ = FloorP U Q := by
  simp only [fromBlocks_conjTranspose,conjTranspose_one,conjTranspose_zero]

omit [DecidableEq Q] in
theorem floor_p_idem : FloorP U Q * FloorP U Q = FloorP U Q := by
  simp [fromBlocks_multiply]

omit [DecidableEq Q] in
theorem floor_p_trace : (FloorP U Q).trace = (Fintype.card U : ℂ) := by
  simp [Matrix.trace,Fintype.sum_sum_type,Matrix.diag]

omit [DecidableEq Q] in
theorem floor_map_trace [Nonempty U] (γ : ℝ) (A : Sq (U ⊕ Q)) :
    (FloorMap U Q γ A).trace = A.trace := by
  rw [floor_map_apply,trace_add,trace_smul,trace_smul,trace_smul]
  have ht : (FloorTau U Q).trace = 1 := by
    rw [trace_smul,floor_p_trace,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')]
  rw [ht,smul_eq_mul,mul_one,← add_smul,sub_add_cancel,one_smul]

end NoncommutingTargetRates
