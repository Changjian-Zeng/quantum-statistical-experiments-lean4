import QuantumCommon.SharedWeight
import QuantumCommon.CommonCompare

/-! Swapping a maximally mixed bit with a pure bit gives opposite
pressure minimizers. Both states commute and have trace one. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

def edgeX (_ : Fin 2) : ℝ := 1 / 2
def edgeY (i : Fin 2) : ℝ := if i = 0 then 1 else 0

def edgeA : Sq (Fin 2) := diagonal (fun i => (edgeX i : ℂ))
def edgeB : Sq (Fin 2) := diagonal (fun i => (edgeY i : ℂ))

theorem edgeX_nn (i : Fin 2) : 0 ≤ edgeX i := by norm_num [edgeX]
theorem edgeY_nn (i : Fin 2) : 0 ≤ edgeY i := by unfold edgeY; split <;> norm_num

theorem edgeA_eq : edgeA = (1 : Sq (Fin 2)) * diagonal (fun i => (edgeX i : ℂ)) *
    (1 : Sq (Fin 2))ᴴ := by simp [edgeA]

theorem edgeB_eq : edgeB = (1 : Sq (Fin 2)) * diagonal (fun i => (edgeY i : ℂ)) *
    (1 : Sq (Fin 2))ᴴ := by simp [edgeB]

theorem edgeA_state : edgeA.PosSemidef ∧ edgeA.trace = 1 := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨edgeX_nn i,rfl⟩
  · norm_num [edgeA, trace_diagonal, edgeX, Fin.sum_univ_two]

theorem edgeB_state : edgeB.PosSemidef ∧ edgeB.trace = 1 := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨edgeY_nn i,rfl⟩
  · norm_num [edgeB, trace_diagonal, edgeY, Fin.sum_univ_two]

def edgeP (s : ℝ) := pressure (sharedWeight (colMass (1 : Sq (Fin 2))) edgeX edgeY)
  (sharedRatio edgeX edgeY) s
def edgeQ (s : ℝ) := pressure (sharedWeight (colMass (1 : Sq (Fin 2))) edgeY edgeX)
  (sharedRatio edgeY edgeX) s

theorem edgeP_eval (s : ℝ) : edgeP s = 1/2 * Real.exp (s * Real.log 2) := by
  norm_num [edgeP, pressure, Fin.sum_univ_two, sharedWeight, sharedRatio, colMass, edgeX, edgeY]

theorem edgeQ_eval (s : ℝ) : edgeQ s = Real.exp (s * Real.log (1/2)) := by
  norm_num [edgeQ, pressure, Fin.sum_univ_two, sharedWeight, sharedRatio, colMass, edgeX, edgeY]

theorem edgePQ (s : ℝ) : edgeP s * edgeQ s = 1/2 := by
  rw [edgeP_eval,edgeQ_eval,mul_assoc,← Real.exp_add,← mul_add,
    Real.log_div (by norm_num) (by norm_num)]
  simp

theorem edgeP_zero : edgeP 0 = 1/2 := by simp [edgeP_eval]
theorem edgeQ_one : edgeQ 1 = 1/2 := by
  rw [edgeQ_eval, one_mul, Real.exp_log (by norm_num)]

theorem edgeP_min {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ edgeP s := by
  rw [edgeP_eval]
  exact le_mul_of_one_le_right (by norm_num)
    (Real.one_le_exp (mul_nonneg hs.1 (Real.log_nonneg (by norm_num))))

theorem edgeQ_min {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ edgeQ s := by
  rw [← edgeQ_one, edgeQ_eval, edgeQ_eval, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_right hs.2 (Real.log_nonpos (by norm_num) (by norm_num))

end QuantumCommon
