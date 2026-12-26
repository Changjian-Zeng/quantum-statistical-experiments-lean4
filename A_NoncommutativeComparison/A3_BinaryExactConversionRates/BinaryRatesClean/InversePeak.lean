import DimensionBound

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms SingleSign CongruentForms QCert Matrix
open QuantumCommon WindowBridge BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {L : Type} {M : ∀ W : Packet L, Sq W.D}

theorem inverse_peak_order (X : Packet L) [Nonempty X.D] (h : (M X).PosDef) :
    (1 : Sq X.D) ≤ topValue M 1 X • (M X)⁻¹ := by
  obtain ⟨P, p, _, e⟩ := eigen_projection h.1
  have inv : (M X)⁻¹ = binEval P (fun i => (h.1.eigenvalues i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    conv_lhs => lhs; rw [← e]
    rw [spectral_mul p]
    simpa [binEval, fun i => mul_inv_cancel₀ (h.eigenvalues_pos i).ne'] using p.total
  rw [top_eigen X h, Real.rpow_one, inv, binEval, Finset.smul_sum, ← p.total]
  apply Finset.sum_le_sum
  intro i _
  have pos := atAngle_proj_pos (p.herm i) (p.idem i)
  have coeff := (one_le_div (h.eigenvalues_pos i)).mpr (le_peak h.1.eigenvalues i)
  rw [smul_smul, ← div_eq_mul_inv]
  simpa only [one_smul] using smul_le_smul_of_nonneg_right coeff pos.nonneg

theorem inverse_peak (X : Packet L) [Nonempty X.D] (h : (M X).PosDef)
    (x : X.D → ℂ) (unit : star x ⬝ᵥ x = 1) :
    1 ≤ topValue M 1 X * (star x ⬝ᵥ ((M X)⁻¹ *ᵥ x)).re := by
  have d := Matrix.le_iff.mp (inverse_peak_order (M := M) X h)
  have a := (Complex.nonneg_iff.mp (d.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, one_mulVec, unit, Complex.one_re,
    smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at a
  exact sub_nonneg.mp a

end ExteriorPowers

#print axioms ExteriorPowers.inverse_peak_order
#print axioms ExteriorPowers.inverse_peak
