import QuantumCommon.MeanFrameSectors

/-! A nonorthogonal simultaneous frame decomposes every row into the
same normalized pure states with their physical, trace-corrected masses. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] [DecidableEq I] {V : Sq I}

def frameKet (V : Sq I) (i : I) : I → ℂ :=
  fun j => (√(colMass V i) : ℂ)⁻¹ * V j i

def framePure (V : Sq I) (i : I) : Sq I := vecProj (frameKet V i)

theorem framePure_eq (hv : IsUnit V) (i : I) :
    framePure V i = (((colMass V i)⁻¹ : ℝ) : ℂ) •
      pairField V (fun k => if k = i then 1 else 0) := by
  have e : (√(colMass V i) : ℂ)⁻¹ * (√(colMass V i) : ℂ)⁻¹ =
      (((colMass V i)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (colMass_pos hv i).le,
      Complex.ofReal_inv]
  ext j k
  rw [framePure,vecProj_apply,pairField,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Finset.sum_eq_single i]
  · rw [Matrix.mul_diagonal,ite_eq_left rfl,Complex.ofReal_one,mul_one,conjTranspose_apply]
    simp only [frameKet,star_mul,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    rw [← e]
    ring
  · intro l _ hl
    rw [Matrix.mul_diagonal,ite_eq_right hl,Complex.ofReal_zero,mul_zero,zero_mul]
  · simp

theorem framePure_state (hv : IsUnit V) (i : I) : IsQuantumState (framePure V i) := by
  have hp : (framePure V i).PosSemidef := vecProj_posSemidef _
  refine ⟨hp,Complex.ext ?_ (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm⟩
  rw [framePure_eq hv,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,pairField,trace_congruence]
  simpa [colMass] using inv_mul_cancel₀ (colMass_pos hv i).ne'

theorem frameKet_unit (hv : IsUnit V) (i : I) : star (frameKet V i) ⬝ᵥ frameKet V i = 1 := by
  have h := (framePure_state hv i).2
  simpa [framePure,vecProj,vecMulVec_apply,trace,dotProduct,mul_comm] using h

theorem framePure_idem (hv : IsUnit V) (i : I) :
    framePure V i * framePure V i = framePure V i := by
  unfold framePure vecProj
  rw [vecMulVec_mul_vecMulVec,frameKet_unit hv,one_smul]

theorem framePure_sum_posDef (hv : IsUnit V) : (∑ i, framePure V i).PosDef := by
  have he : (∑ i, framePure V i) = pairField V (fun i => (colMass V i)⁻¹) := by
    rw [mean_field_decompose]
    exact Finset.sum_congr rfl (fun i _ => framePure_eq hv i)
  rw [he]
  apply hv.posDef_star_right_conjugate_iff.mpr
  exact realDiag_pos (fun i => inv_pos.mpr (colMass_pos hv i))

theorem framePure_decompose (hv : IsUnit V) (a : I → ℝ) :
    pairField V a = ∑ i, ((a i * colMass V i : ℝ) : ℂ) • framePure V i := by
  rw [mean_field_decompose V a]
  apply Finset.sum_congr rfl
  intro i _
  rw [framePure_eq hv,smul_smul,← Complex.ofReal_mul,
    mul_assoc,mul_inv_cancel₀ (colMass_pos hv i).ne',mul_one]

end QuantumCommon
