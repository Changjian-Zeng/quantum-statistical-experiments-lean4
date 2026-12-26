import ArcScalar
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

theorem arc_negative {δ : ℝ} (hd : 0 < δ) (k : ℕ)
    (hk : 2 + 4 / δ^2 < (k:ℝ)) {z : ℂ} (h : ‖z‖ = 1) (hz : δ ≤ ‖z-1‖) :
    ((arcSum k).eval z).re ≤ -1 := by
  have u := congrArg Complex.re (arc_formula k z h)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,Complex.add_re,Complex.sub_re,Complex.one_re,mul_zero,sub_zero] at u
  have he : ‖z-1‖^2 = 2 - 2*z.re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    have g := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply,h] at g
    linarith
  have nb : -(1:ℝ) ≤ (z^k).re := by
    have w := Complex.abs_re_le_norm (z^k)
    rw [norm_pow,h,one_pow] at w
    exact (abs_le.mp w).1
  have hp : 0 < ‖z-1‖^2 := pow_pos (hd.trans_le hz) _
  have bound : 4 / ‖z-1‖^2 < (k:ℝ)-2 := by
    have d := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num)
      (pow_pos hd 2) (pow_le_pow_left₀ hd.le hz 2)
    linarith
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [u,nb,(div_lt_iff₀ hp).mp bound,congrArg (fun s : ℝ => s * k) he]

theorem arc_attenuate {t : ℝ} (ht : 0 < t) (a : ℂ) (ha : a.re ≤ -1)
    (s : t * ‖a‖^2 ≤ 1) : ‖1 + (t:ℂ)*a‖ ≤ exp (-(t/2)) := by
  have p : ‖1 + (t:ℂ)*a‖^2 ≤ exp (-(t/2))^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,sq (exp _),← exp_add]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at s
    nlinarith only [mul_le_mul_of_nonneg_left s ht.le,mul_le_mul_of_nonneg_left ha ht.le,
      Real.add_one_le_exp (-(t/2) + -(t/2))]
  nlinarith [exp_pos (-(t/2))]
end NearForms
#print axioms NearForms.arc_negative
#print axioms NearForms.arc_attenuate
