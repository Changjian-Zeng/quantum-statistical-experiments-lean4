import QuantumCommon.SpinRecordAction
import QuantumCommon.OrderedState

/-! Ordered diagonal form for all two-dimensional quantum states. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

theorem spin_diagonalize (X : Matrix (Fin 2) (Fin 2) ℂ) (hx : IsQuantumState X) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ), Uᴴ * U = 1 ∧
      0 ≤ p ∧ p ≤ 1/2 ∧ X = U * spinDiag p 1 * Uᴴ := by
  obtain ⟨x,q,hs,_,hn,ha,he⟩ := ordered_state hx.1
  let U := (Matrix.of x)ᵀ
  have hu : Uᴴ * U = 1 := mul_eq_one_comm.mp ((triangle_columns x).trans hs)
  have hd : X = U * diagonal (fun i => (q i : ℂ)) * Uᴴ :=
    he.symm.trans (spectral_state_diag U q)
  have ht := hx.2
  rw [hd, trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, trace_diagonal,
    Fin.sum_univ_two, ← Complex.ofReal_add, Complex.ofReal_eq_one] at ht
  have ho : q 1 ≤ q 0 := ha (by decide)
  refine ⟨U, q 1, hu, hn 1, by linarith, ?_⟩
  have heq : diagonal (fun i => (q i : ℂ)) = spinDiag (q 1) 1 := by
    unfold spinDiag
    congr 1
    funext i
    fin_cases i
    · simp [show q 0 = 1 - q 1 by linarith]
    · simp
  rw [hd, heq]

variable {X U : Matrix (Fin 2) (Fin 2) ℂ} {p : ℝ}

theorem spin_diag_unit_pos (hx : IsUnit X) (hp : 0 ≤ p)
    (he : X = U * spinDiag p 1 * Uᴴ) : 0 < p := by
  have hd := ((Matrix.isUnit_iff_isUnit_det X).mp hx).ne_zero
  refine lt_of_le_of_ne hp (fun hz => hd ?_)
  rw [he, Matrix.det_mul, Matrix.det_mul, spin_diag_det, ← hz]
  simp

theorem spin_diag_pos (hx : X.PosDef) (hp : 0 ≤ p)
    (he : X = U * spinDiag p 1 * Uᴴ) : 0 < p :=
  spin_diag_unit_pos hx.isUnit hp he

theorem spin_diag_half (hu : Uᴴ * U = 1) (he : X = U * spinDiag p 1 * Uᴴ)
    (hp : p = 1/2) :
    X = ((1/2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hd : spinDiag p 1 = ((1/2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hp, spinDiag, Matrix.one_apply]
  rw [he, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hu]

end QuantumCommon
