import QuantumCommon.WinBase

/-! Restrict the first auxiliary state to the support of the second.
    Commutation with the support projection is sufficient. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {W : Type} [Fintype W] [DecidableEq W] {D S : Sq W}

theorem winCommute_proj (hd : D.PosSemidef) (hc : D*S = S*D) :
    D * binFlagProj S = binFlagProj S * D := by
  obtain ⟨R,hr⟩ := binFlagProj_factor S
  have hp := (binFlagProj_effect S).1.1.eq
  have he : binFlagProj S * D * binFlagProj S = D * binFlagProj S := by
    calc
      _ = binFlagProj S * D * (S * R) := by rw [← hr]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ D, hc,
        ← Matrix.mul_assoc, binFlagProj_fix, ← hc, Matrix.mul_assoc, ← hr]
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    hp, hd.1.eq, ← Matrix.mul_assoc] at he'
  exact he.symm.trans he'

theorem winCommute_full (hs : S.PosDef) : binFlagProj S = 1 := by
  have h := congrArg (fun X : Sq W => X * S⁻¹) (binFlagProj_fix S)
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S
    (S.isUnit_iff_isUnit_det.mp hs.isUnit), Matrix.mul_one] at h

theorem winCommute_cut (hd : IsQuantumState D) (hne : D*S ≠ 0)
    (hc : D*binFlagProj S = binFlagProj S*D) :
    ∃ (R : Sq W) (c : ℂ), IsQuantumState R ∧ (c • D - R).PosSemidef ∧
      c • (binFlagProj S * D * (binFlagProj S)ᴴ) = R ∧ ∃ F : Sq W, R = S * F := by
  let P := binFlagProj S
  have hp : Pᴴ = P := (binFlagProj_effect S).1.1.eq
  have hi : P * P = P := arcOrbitProj_idem _
  have he : P * D * Pᴴ = D * P := by
    rw [hp, ← hc, Matrix.mul_assoc, hi]
  have hy := hd.1.mul_mul_conjTranspose_same P
  have hy' : (D - P*D*Pᴴ).PosSemidef := by
    have h' := he
    rw [hp] at h'
    have h := hd.1.mul_mul_conjTranspose_same (1-P)
    rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h', sub_self, sub_zero] at h
    rwa [he, hc]
  let z := (P*D*Pᴴ).trace
  have hz : z ≠ 0 := by
    intro h
    have hz' := hy.trace_eq_zero_iff.mp h
    rw [he] at hz'
    exact hne (by rw [← binFlagProj_fix S, ← Matrix.mul_assoc, hz', Matrix.zero_mul])
  have hpos : 0 ≤ z⁻¹ := by
    obtain ⟨hr,him⟩ := Complex.nonneg_iff.mp hy.trace_nonneg
    have hreal : (z.re:ℂ) = z := Complex.ext rfl him
    rw [← hreal]
    exact_mod_cast inv_nonneg.mpr hr
  refine ⟨z⁻¹ • (P*D*Pᴴ), z⁻¹, ⟨hy.smul hpos, ?_⟩, ?_, rfl, ?_⟩
  · rw [trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hz
  · rw [← smul_sub]
    exact hy'.smul hpos
  · obtain ⟨F,hF⟩ := binFlagProj_factor S
    refine ⟨z⁻¹ • (F*D*Pᴴ), ?_⟩
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hF]

end QuantumCommon
