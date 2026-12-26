import SphereBase
import ComplexJacobian

noncomputable section

namespace SphereMoments

open Matrix QCert MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}

theorem shift_det (h : A.PosDef) :
    LinearMap.det (realAction (CFC.sqrt (A⁻¹))) = A.det.re⁻¹ := by
  obtain ⟨p, q⟩ := Complex.pos_iff.mp h.det_pos
  have e : (A.det.re : ℂ) = A.det := Complex.ext rfl q
  rw [real_det_normSq, Complex.normSq_eq_norm_sq, ← norm_pow, ← Matrix.det_pow,
    CFC.sq_sqrt _ h.inv.posSemidef.nonneg, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, norm_inv, ← e, Complex.norm_of_nonneg p.le]
  rfl

theorem shift_embedding (h : A.PosDef) :
    MeasurableEmbedding (realAction (CFC.sqrt (A⁻¹))) := by
  have ne : LinearMap.det (realAction (CFC.sqrt (A⁻¹))) ≠ 0 :=
    (shift_det h).trans_ne (inv_ne_zero (Complex.pos_iff.mp h.det_pos).1.ne')
  let e := (realAction (CFC.sqrt (A⁻¹))).equivOfDetNeZero ne
  exact e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem shift_map (h : A.PosDef) :
    (baseVol D).map (realAction (CFC.sqrt (A⁻¹))) = ENNReal.ofReal A.det.re • baseVol D := by
  let _ := base_haar D
  have p := (Complex.pos_iff.mp h.det_pos).1
  have ne : LinearMap.det (realAction (CFC.sqrt (A⁻¹))) ≠ 0 :=
    (shift_det h).trans_ne (inv_ne_zero p.ne')
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ ne, shift_det h, inv_inv,
    abs_of_pos p]

theorem shift_integral (h : A.PosDef) (F : Space D → ℝ) :
    (∫ z, F (realAction (CFC.sqrt (A⁻¹)) z) ∂baseVol D) =
      A.det.re * ∫ z, F z ∂baseVol D := by
  rw [← (shift_embedding h).integral_map, shift_map h, integral_smul_measure,
    ENNReal.toReal_ofReal (Complex.pos_iff.mp h.det_pos).1.le, smul_eq_mul]

theorem shift_integrable (h : A.PosDef) (F : Space D → ℝ) :
    Integrable (fun z => F (realAction (CFC.sqrt (A⁻¹)) z)) (baseVol D) ↔
      Integrable F (baseVol D) := by
  change Integrable (F ∘ realAction (CFC.sqrt (A⁻¹))) (baseVol D) ↔ _
  rw [← (shift_embedding h).integrable_map_iff, shift_map h,
    integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (Complex.pos_iff.mp h.det_pos).1)
      ENNReal.ofReal_ne_top]

end SphereMoments

#print axioms SphereMoments.shift_det
#print axioms SphereMoments.shift_embedding
#print axioms SphereMoments.shift_map
#print axioms SphereMoments.shift_integral
#print axioms SphereMoments.shift_integrable
