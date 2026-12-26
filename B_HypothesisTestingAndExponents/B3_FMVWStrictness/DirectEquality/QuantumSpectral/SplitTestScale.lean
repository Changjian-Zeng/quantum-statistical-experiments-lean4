import QuantumSpectral.SplitTestEndpoint
import QuantumSpectral.GroupsScale

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M T : Space d} {a r c : ℝ}


theorem split_scale_matrix (T : Space d) (c : ℝ) :
    Real.exp c • T ≤ 1 ↔ T ≤ Real.exp (-c) • (1 : Space d) := by
  rw [Matrix.le_iff,Matrix.le_iff]
  constructor
  · intro h
    have z := h.smul (Real.exp_pos (-c)).le
    rwa [smul_sub,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] at z
  · intro h
    have z := h.smul (Real.exp_pos c).le
    rwa [smul_sub,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul] at z

theorem split_tilt_pos (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (h : ℝ) : 0 < opNorm (tilt G M h) :=
  split_op_pos (tilt_psd pg hm.1 h) (tilt_ne_zero pg hm sup h)

/-- The endpoint is finite precisely on the supported inputs. -/
theorem split_endpoint_iff (pg : G.PosSemidef) (hm : M ∈ flatStates d) (a r : ℝ) :
    Real.exp a • M ≤ Real.exp r • G ↔
      matPosRpow G 0 * M = M ∧ a ≤ r - Real.log (opNorm (tilt G M 1)) := by
  rw [split_power_unit (pg.smul (Real.exp_pos r).le) (hm.1.smul (Real.exp_pos a).le),
    ← moment_support_scale pg M a r,tilt_exp_scale pg M a r 1,one_mul,
    split_scale_matrix,neg_sub,← split_op_le (tilt_psd pg hm.1 1) (Real.exp_pos _).le]
  apply and_congr_right
  intro sup
  rw [← Real.log_le_iff_le_exp (split_tilt_pos pg hm sup 1)]
  constructor <;> intro h <;> linarith only [h]

end QuantumSpectral
