import QuantumCommon.PulseLog
import Mathlib.Analysis.SpecialFunctions.Exponential
import QuantumCommon.PulseReturnPair
import QuantumCommon.PulseRecover

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (G : StarSubalgebra ℂ (PulseSpace ι κ))
  {C J : PulseSpace ι κ} {z : ℂ}

theorem pulse_recover_cancel
    (hcom : ∀ V ∈ G, Commute C V) (hj : J ∈ G) (hz : z ≠ 0)
    (he : ∀ V ∈ G, trace ((z • (exp (C+J)).1)*V.1) = trace ((z • (exp (C+J)).2)*V.2)) :
    ∀ V ∈ G, trace ((exp C).1 * V.1) = trace ((exp C).2 * V.2) := by
  let : NormedAlgebra ℚ (PulseSpace ι κ) := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  have hJ : exp J * exp (-J) = 1 := by
    rw [← exp_add_of_commute (Commute.refl J).neg_right,add_neg_cancel,exp_zero]
  intro V hv
  have h := he (exp (-J) * V) (G.mul_mem (pulse_exp G (G.neg_mem hj)) hv)
  have hs : exp (C+J) * (exp (-J)*V) = exp C * V := by
    rw [exp_add_of_commute (hcom _ hj),mul_assoc,← mul_assoc (exp J),hJ,one_mul]
  rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul] at h
  change z * trace ((exp (C+J) * (exp (-J)*V)).1) = z * trace ((exp (C+J) * (exp (-J)*V)).2) at h
  rw [hs] at h
  exact mul_left_cancel₀ hz h

theorem pulse_recover_center (hc : IsSelfAdjoint C)
    (hcom : ∀ V ∈ G, Commute C V) (hj : J ∈ G) (hz : z ≠ 0)
    (he : ∀ V ∈ G, trace ((z • (exp (C+J)).1)*V.1) = trace ((z • (exp (C+J)).2)*V.2)) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι, ∀ V ∈ G,
      Φ.apply ((exp C).1 * V.1) = (exp C).2 * V.2 ∧
      Ψ.apply ((exp C).2 * V.2) = (exp C).1 * V.1 := by
  let : NormedAlgebra ℚ (PulseSpace ι κ) := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  let D := (2:ℝ)⁻¹ • C
  have hd : star D = D := by
    unfold D
    rw [star_smul,star_trivial,hc]
  have h2 : D + D = C := by
    unfold D
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹=1 by norm_num,one_smul]
  have hh : exp C = star (exp D) * exp D := by
    rw [NormedSpace.star_exp,hd,← exp_add_of_commute (Commute.refl D),h2]
  have hm : 0 ≤ exp C := hh.symm ▸ star_mul_self_nonneg (exp D)
  have hr : (exp C).1.PosDef := by
    apply (Matrix.nonneg_iff_posSemidef.mp hm.1).posDef_iff_isUnit.mpr
    exact (isUnit_exp C).map (RingHom.fst _ _)
  have hs : (exp C).2.PosDef := by
    apply (Matrix.nonneg_iff_posSemidef.mp hm.2).posDef_iff_isUnit.mpr
    exact (isUnit_exp C).map (RingHom.snd _ _)
  exact pulse_recover_both G hr hs (pulse_recover_cancel G hcom hj hz he)
    (fun V hv => congrArg Prod.fst (hcom V hv).exp_left.eq)
    (fun V hv => congrArg Prod.snd (hcom V hv).exp_left.eq)

end QuantumCommon
