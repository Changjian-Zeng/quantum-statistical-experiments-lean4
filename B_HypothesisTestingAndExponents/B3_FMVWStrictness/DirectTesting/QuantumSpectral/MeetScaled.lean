import QuantumSpectral.MeetPairTrace
import QuantumSpectral.MeetShortRank
import QuantumSpectral.GroupsScale

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M : Space d} {x y : ℝ}

theorem meet_scaled (pg : G.PosSemidef) (pm : M.PosSemidef) (r h p : ℝ) :
    (matPosRpow (tilt (Real.exp r • G) M h) p).trace.re =
      Real.exp (p * -(h*r)) * (matPosRpow (tilt G M h) p).trace.re := by
  have t := tilt_exp_scale pg M 0 r h
  rw [Real.exp_zero,one_smul,zero_sub] at t
  rw [t,moment_exp_scale (tilt_psd pg pm h), trace_smul,Complex.smul_re,smul_eq_mul]

theorem meet_scaled_left (hx : 0 < x) (hy : 0 < y) (r h p : ℝ) :
    (matPosRpow (tilt (Real.exp r • shortP) (shortDiag x y) h) p).trace.re =
      Real.exp (p * -(h*r)) * ((x*shortU h)^p + (y*shortV h)^p) := by
  rw [meet_scaled shortP_flat.1 (shortDiag_psd hx.le hy.le),meet_pair_trace_left hx hy]

theorem meet_scaled_right (hx : 0 < x) (hy : 0 < y) (r h p : ℝ) :
    (matPosRpow (tilt (Real.exp r • shortQ) (shortDiag y x) h) p).trace.re =
      Real.exp (p * -(h*r)) * ((x*shortU h)^p + (y*shortV h)^p) := by
  rw [meet_scaled shortQ_flat.1 (shortDiag_psd hy.le hx.le),meet_pair_trace_right hy hx,
    add_comm ((y*shortV h)^p)]

theorem meet_support_left (x y r : ℝ) :
    supportProj (Real.exp r • shortP) * shortDiag x y = shortDiag x y := by
  unfold supportProj
  rw [moment_exp_scale shortP_flat.1,zero_mul,Real.exp_zero,one_smul]
  exact ((short_meet _).mp (by rw [shortJ_diag,shortDiag_mul,one_mul,one_mul])).1

theorem meet_support_right (x y r : ℝ) :
    supportProj (Real.exp r • shortQ) * shortDiag y x = shortDiag y x := by
  unfold supportProj
  rw [moment_exp_scale shortQ_flat.1,zero_mul,Real.exp_zero,one_smul]
  exact ((short_meet _).mp (by rw [shortJ_diag,shortDiag_mul,one_mul,one_mul])).2

end QuantumSpectral

#print axioms QuantumSpectral.meet_scaled
#print axioms QuantumSpectral.meet_scaled_left
#print axioms QuantumSpectral.meet_scaled_right
#print axioms QuantumSpectral.meet_support_left
#print axioms QuantumSpectral.meet_support_right
