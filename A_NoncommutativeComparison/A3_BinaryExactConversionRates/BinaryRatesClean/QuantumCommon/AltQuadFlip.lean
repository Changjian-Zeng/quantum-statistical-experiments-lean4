import QuantumCommon.AltQuadPhase

/-! The two experiments in the phase example have a common unitary channel. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 450000

def altPhaseFlip : Sq (Fin 2) := !![0,1;1,0]

theorem altPhaseFlip_unit : altPhaseFlipᴴ * altPhaseFlip = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [altPhaseFlip, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem altPhaseFlip_coisometry : altPhaseFlip * altPhaseFlipᴴ = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [altPhaseFlip, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

def altPhaseChannel : CPTPMap (Fin 2) (Fin 2) where
  krausLen := 1
  kraus := fun _ => altPhaseFlip
  trace_preserving := by rw [Fintype.sum_unique,altPhaseFlip_unit]

theorem altPhaseFlip_intertwine :
    altPhasePair true 0 * altPhaseFlip = altPhaseFlip * altPhasePair false 0 := by
  have h : altPhaseRoot true * altPhaseFlip = altPhaseFlip * altPhaseRoot false := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [altPhaseFlip, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        altPhaseRoot, vecProj_apply, Complex.star_def, Complex.real_smul]
  exact frame_intertwine_mpow (altPhaseRoot_pos true).1 (altPhaseRoot_pos false).1 h 2

theorem altPhaseChannel_dual (s : ℝ) :
    meanDualApply altPhaseChannel (mpow (altPhasePair true 0) s) =
      mpow (altPhasePair false 0) s := by
  change (∑ _ : Fin 1, altPhaseFlipᴴ * mpow (altPhasePair true 0) s * altPhaseFlip) = _
  rw [Fintype.sum_unique, Matrix.mul_assoc,
    frame_intertwine_mpow (altPhasePair_pos true 0).1 (altPhasePair_pos false 0).1
      altPhaseFlip_intertwine, ← Matrix.mul_assoc, altPhaseFlip_unit, Matrix.one_mul]

theorem altPhaseChannel_meets :
    WinMeets (altPhaseFace false) (altPhaseFace true) altPhaseChannel 1 := by
  refine ⟨?_,le_rfl,?_⟩
  · let K (b : Bool) : Sq (Fin 2) := (altPhaseFace b).core
    have h (b : Bool) : K b = (1/2:ℝ) • (1 : Sq (Fin 2)) := by
      let U := (1 : Sq (Fin 2))
      change Uᴴ * (Uᴴ * (altPhasePair b 1) * U) * U = _
      simp [U,altPhasePair]
    change (∑ _ : Fin 1, altPhaseFlip * K false * altPhaseFlipᴴ) = K true
    rw [Fintype.sum_unique,h,h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,altPhaseFlip_coisometry]
  · intro s _ _ _
    let U := (1 : Sq (Fin 2)) * 1
    change (s⁻¹ • (Uᴴ * mpow (altPhasePair false 0) (-s) * U -
      ((1:ℝ)^(-s)) • meanDualApply altPhaseChannel
        (Uᴴ * mpow (altPhasePair true 0) (-s) * U))).PosSemidef
    simp only [U,Matrix.one_mul,conjTranspose_one,Matrix.mul_one,Real.one_rpow,
      one_smul,altPhaseChannel_dual,sub_self,smul_zero]
    exact PosSemidef.zero

end QuantumCommon
