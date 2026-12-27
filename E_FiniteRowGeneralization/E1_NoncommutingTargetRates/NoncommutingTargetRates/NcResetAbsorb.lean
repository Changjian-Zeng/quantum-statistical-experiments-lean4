import NcResetTrace

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q I O R : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem reset_hermitian_le (P Z : Sq O) {p : ℝ} (hp : P * P = P) (hpa : Pᴴ = P)
    (hz : P * Z = Z) (hza : Zᴴ = Z) (hn : ‖Z‖ ≤ p) : -Z ≤ p • P := by
  have he := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,hpa,hza] at he
  have hf : P * (-Z) * Pᴴ = -Z := by rw [hpa,Matrix.mul_neg,hz,Matrix.neg_mul,he]
  have ht := floor_error_le (p := p) P (-Z)
    (by rw [hf]; exact (show Z.IsHermitian from hza).neg) (by rw [norm_neg]; exact hn)
  rwa [hf,hpa,hp] at ht

theorem reset_reserve (T : Sq I →ₗ[ℂ] Sq O) (P : Sq O) (p q : ℝ) (Z : Sq O)
    (hl : p • ((1:Sq I) ⊗ₖ P) ≤ choiOnPairs T) (hp : P * P = P) (hpa : Pᴴ = P)
    (hz : P * Z = Z) (hza : Zᴴ = Z) (hn : ‖Z‖ ≤ p-q) :
    q • ((1:Sq I) ⊗ₖ P) ≤ choiOnPairs (T + ResetTrace I Z) := by
  have he := neg_le_iff_add_nonneg.mp (reset_hermitian_le P Z hp hpa hz hza hn)
  have hh := ((PosSemidef.one (n := I) (R := ℂ)).kronecker
    (Matrix.nonneg_iff_posSemidef.mp he)).nonneg
  rw [kronecker_add,kronecker_smul,sub_smul,sub_add_eq_add_sub] at hh
  rw [reset_choi_add]
  exact (sub_nonneg.mp hh).trans (add_le_add_left hl _)

theorem reset_absorb (T : Sq I →ₗ[ℂ] Sq O) (P : Sq O) (p : ℝ) (Z : Sq O)
    (ht : ∀ A, (T A).trace = A.trace)
    (hl : p • ((1:Sq I) ⊗ₖ P) ≤ choiOnPairs T) (hp : P * P = P) (hpa : Pᴴ = P)
    (hz : P * Z = Z) (hza : Zᴴ = Z) (htr : Z.trace = 0) (hn : ‖Z‖ ≤ p) :
    QCert.channel (T + ResetTrace I Z) := by
  have hh := reset_reserve T P p 0 Z hl hp hpa hz hza (by simpa using hn)
  rw [zero_smul] at hh
  exact (channel_iff_choi _).mpr ⟨reset_tp T Z ht htr,Matrix.nonneg_iff_posSemidef.mp hh⟩

end NoncommutingTargetRates
