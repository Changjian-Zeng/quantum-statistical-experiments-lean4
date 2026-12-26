import QuantumCommon.CalibInverse
import QuantumCommon.CalibBound

/-! Exact inversion of the reported outputs and the reserved failure branch. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι]

def reportMix (P : Matrix τ τ ℝ) (Y : τ → Matrix ι ι ℂ) (i : τ) :
    Matrix ι ι ℂ := ∑ j, (P i j : ℂ) • Y j

def calibratedRows (Y F : τ → Matrix ι ι ℂ) (P : Matrix τ τ ℝ) (f : τ → ℝ) :
    τ → Matrix ι ι ℂ := reportMix P⁻¹ (fun i => Y i - (f i : ℂ) • F i)

omit [DecidableEq τ] [Fintype ι] in
theorem report_mix_mul (P Q : Matrix τ τ ℝ) (Y : τ → Matrix ι ι ℂ) :
    reportMix P (reportMix Q Y) = reportMix (P * Q) Y := by
  funext i
  simp only [reportMix, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

omit [Fintype ι] in
theorem report_mix_id (Y : τ → Matrix ι ι ℂ) : reportMix 1 Y = Y := by
  funext i
  simp [reportMix, Matrix.one_apply]

omit [Fintype ι] in
theorem calibration_identity (Y F : τ → Matrix ι ι ℂ) (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (hu : IsUnit P.det) (i : τ) :
    (∑ j, (P i j : ℂ) • calibratedRows Y F P f j) + (f i : ℂ) • F i = Y i := by
  change reportMix P (calibratedRows Y F P f) i + _ = _
  rw [calibratedRows, report_mix_mul, Matrix.mul_nonsing_inv P hu, report_mix_id]
  exact sub_add_cancel _ _

theorem calibration_trace {Y F : τ → Matrix ι ι ℂ} (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (hu : IsUnit P.det) (hw : ∀ i, (∑ t, P i t) + f i = 1) (i : τ) :
    (calibratedRows Y F P f i).trace = 1 := by
  have hh : (∑ j, P⁻¹ i j * (1 - f j)) = 1 := by
    have he : (fun j => 1 - f j) = P *ᵥ (fun _ => (1:ℝ)) := by
      funext j
      simpa [Matrix.mulVec, dotProduct] using (sub_eq_iff_eq_add.mpr (hw j).symm)
    change (P⁻¹ *ᵥ (fun j => 1 - f j)) i = 1
    rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hu, Matrix.one_mulVec]
  have ht (j : τ) : (Y j - (f j : ℂ) • F j).trace = 1 - f j := by
    rw [Matrix.trace_sub, Matrix.trace_smul, (hy j).2, (hf j).2, smul_eq_mul, mul_one]
  simp only [calibratedRows, reportMix, Matrix.trace_sum, Matrix.trace_smul, ht, smul_eq_mul]
  exact_mod_cast hh

omit [DecidableEq τ] in
theorem calib_sum_range (A : τ → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ)
    (h : ∀ i, LinearMap.range (A i).mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    LinearMap.range (∑ i, A i).mulVecLin ≤ LinearMap.range Y.mulVecLin := by
  rintro _ ⟨v,rfl⟩
  rw [Matrix.mulVecLin_apply,Matrix.sum_mulVec]
  exact Submodule.sum_mem _ (fun i _ => h i ⟨v,rfl⟩)

theorem calibration_range {Y F : τ → Matrix ι ι ℂ} (P : Matrix τ τ ℝ) (f : τ → ℝ)
    (hs : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (hp : ∀ i j, P⁻¹ i j ≠ 0 →
      LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (i : τ) :
    LinearMap.range (calibratedRows Y F P f i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
  apply calib_sum_range
  intro j
  rintro _ ⟨v,rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  by_cases h : P⁻¹ i j = 0
  · rw [h, Complex.ofReal_zero, zero_smul]
    exact Submodule.zero_mem _
  · apply hp i j h
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨v,rfl⟩
      (Submodule.smul_mem _ _ (hs j ⟨v,rfl⟩)))

end QuantumCommon
