import QuantumCommon.PulseReturnRotation

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem pulse_velocity (A : StarSubalgebra ℂ (PulseSpace ι κ))
    {g : ℝ → PulseSpace ι κ} {X : PulseSpace ι κ}
    (hg : HasDerivAt g X 0) (h : ∀ s, g s ∈ A) : X ∈ A := by
  let M := A.toSubalgebra.toSubmodule.restrictScalars ℝ
  apply M.isClosed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hg)
  exact Eventually.of_forall fun t => M.smul_mem _ (M.sub_mem (h _) (h _))

theorem pulse_difference (A : StarSubalgebra ℂ (PulseSpace ι κ))
    (H L : PulseSpace ι κ) (h : ∀ s, pulseRotation H s * pulseRotation (-L) s ∈ A) :
    L - H ∈ A := by
  have d := pulse_velocity A ((pulse_rotation_deriv H).mul (pulse_rotation_deriv (-L))) h
  rw [pulse_rotation_zero,pulse_rotation_zero,mul_one,one_mul,← smul_add] at d
  have hne : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have h' := (A.toSubalgebra.toSubmodule.smul_mem_iff hne).mp d
  change L - H ∈ A.toSubalgebra
  simpa only [neg_add,neg_neg,sub_eq_add_neg,add_comm] using A.neg_mem h'

theorem pulse_commutator (A : StarSubalgebra ℂ (PulseSpace ι κ))
    (H : PulseSpace ι κ) (hH : star H = H)
    (h : ∀ s, ∀ X ∈ A, pulseRotation H s * X * star (pulseRotation H s) ∈ A) :
    ∀ X ∈ A, H * X - X * H ∈ A := by
  intro X hX
  have h' : ∀ s, pulseRotation H s * X * pulseRotation (-H) s ∈ A := by
    intro s
    rw [← pulse_rotation_adjoint hH]
    exact h s X hX
  have d := pulse_velocity A
    (((pulse_rotation_deriv H).mul_const X).mul (pulse_rotation_deriv (-H))) h'
  rw [pulse_rotation_zero,pulse_rotation_zero,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
    mul_neg,← smul_add,← sub_eq_add_neg] at d
  exact (A.toSubalgebra.toSubmodule.smul_mem_iff
    (div_ne_zero Complex.I_ne_zero (by norm_num : (2:ℂ) ≠ 0))).mp d

end QuantumCommon
