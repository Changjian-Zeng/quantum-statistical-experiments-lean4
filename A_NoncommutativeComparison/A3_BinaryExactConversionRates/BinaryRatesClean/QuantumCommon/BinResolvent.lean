import QuantumCommon.BinSlopeMass
import QuantumCommon.BinMatrix

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

theorem binG_resolvent (N : ℕ) (i : Fin (N+1)) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    binG (2^i.val * (x⁻¹ * (binNorm N * t))) =
      t * (x * binAux N i + t)⁻¹ := by
  have hn := binNorm_pos N
  unfold binG binAux
  field_simp

theorem binF_resolvent (N : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    binF N (x⁻¹ * (binNorm N * t)) =
      t * ∑ i : Fin (N+1), binWeight N i.val * (x * binAux N i + t)⁻¹ := by
  unfold binF binMean
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [zero_add, binG_resolvent N i hx ht]
  ring

theorem binAux_inverse (N : ℕ) {x : U → ℝ} {t : ℝ}
    (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    ((realDiag x ⊗ₖ realDiag (binAux N)) + t • (1 : Sq (U × Fin (N+1))))⁻¹ =
      realDiag (fun p : U × Fin (N+1) => (x p.1 * binAux N p.2 + t)⁻¹) := by
  have h : realDiag x ⊗ₖ realDiag (binAux N) + t • (1 : Sq (U × Fin (N+1))) =
      realDiag (fun p : U × Fin (N+1) => x p.1 * binAux N p.2 + t) := by
    unfold realDiag
    rw [diagonal_kronecker_diagonal]
    ext i j
    by_cases e : i = j
    · subst j; simp [Complex.real_smul]
    · simp [one_apply_ne e, e]
  rw [h]
  apply inv_eq_right_inv
  unfold realDiag
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := U × Fin (N+1)) (α := ℂ) using 2
  funext i
  have hn : x i.1 * binAux N i.2 + t ≠ 0 :=
    (add_pos (mul_pos (hx _) (binAux_pos _ _)) ht).ne'
  simp only [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn)]

end QuantumCommon
