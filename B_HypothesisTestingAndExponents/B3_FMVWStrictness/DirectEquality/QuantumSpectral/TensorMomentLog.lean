import QuantumSpectral.TensorMomentScalar
import QuantumSpectral.GroupsScale

/-! Scalar threshold of an interior interpolation witness. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M : Space d} {h p : ℝ}

theorem moment_log_general (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (a r h : ℝ) (hp : 0 < p) :
    (matPosRpow (tilt (Real.exp r • G) (Real.exp a • M) h) p).trace.re ≤ 1 ↔
      a ≤ h*r - Real.log (schattenNorm (tilt G M h) p) := by
  rw [tilt_exp_scale pg M a r h,moment_exp_scale (tilt_psd pg hm.1 h),
    trace_smul,Complex.smul_re,smul_eq_mul]
  exact moment_exp_log (tilt_psd pg hm.1 h) hp (tilt_moment_pos pg hm sup h hp) a (h*r)

theorem moment_log_iff (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (a r : ℝ) (hi : h ∈ Ioo (0:ℝ) 1) :
    (matPosRpow (tilt (Real.exp r • G) (Real.exp a • M) h) (1/(1-h))).trace.re ≤ 1 ↔
      a ≤ h*r - Real.log (schattenNorm (tilt G M h) (1/(1-h))) :=
  moment_log_general pg hm sup a r h (one_div_pos.mpr (sub_pos.mpr hi.2))

end QuantumSpectral

#print axioms QuantumSpectral.moment_log_general
#print axioms QuantumSpectral.moment_log_iff
