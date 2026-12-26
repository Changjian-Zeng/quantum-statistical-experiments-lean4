import QuantumCommon.MeanDualPreparation
import QuantumCommon.EdgeCritical

/-! The two columns have norm one and overlap 2uv. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

def meanFrame (u v : ℝ) : Sq (Fin 2) := !![(u:ℂ),(v:ℂ);(v:ℂ),(u:ℂ)]

def meanOutput (u v w : ℝ) : Sq (Fin 2) := pairField (meanFrame u v) (bernLaw w)

variable {u v w : ℝ}

theorem mean_frame_adjoint (u v : ℝ) : (meanFrame u v)ᴴ = meanFrame u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [meanFrame]

theorem mean_frame_unit (hv : 0 < v) (hu : v < u) : IsUnit (meanFrame u v) := by
  apply (meanFrame u v).isUnit_iff_isUnit_det.mpr
  rw [Matrix.det_fin_two,isUnit_iff_ne_zero]
  simp [meanFrame]
  have e : u * u - v * v ≠ 0 := by nlinarith
  exact_mod_cast e

theorem mean_frame_mass (e : u^2 + v^2 = 1) (i : Fin 2) :
    colMass (meanFrame u v) i = 1 := by
  rw [colMass,mean_frame_adjoint]
  fin_cases i <;> simp [meanFrame,Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith

theorem mean_frame_input (hw : w ∈ Set.Ioo (0:ℝ) 1) : IsFaithfulState (bernState w) := by
  refine ⟨?_,(bern_state ⟨hw.1.le,hw.2.le⟩).2⟩
  apply PosDef.diagonal
  intro i
  apply Complex.pos_iff.mpr
  fin_cases i
  · exact ⟨hw.1,rfl⟩
  · exact ⟨sub_pos.mpr hw.2,rfl⟩

theorem mean_frame_output (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) : IsFaithfulState (meanOutput u v w) := by
  obtain ⟨T,hT⟩ := mean_label_channel (mean_frame_mass e)
  have h : T.apply (bernState w) = meanOutput u v w := hT (bernLaw w)
  have hp := mean_frame_input hw
  refine ⟨?_,by rw [← h,T.apply_trace,hp.2]⟩
  change (meanFrame u v * bernState w * (meanFrame u v)ᴴ).PosDef
  refine (hp.1.posSemidef.mul_mul_conjTranspose_same _).posDef_iff_isUnit.mpr ?_
  rw [mean_frame_adjoint]
  exact ((mean_frame_unit hv hu).mul hp.1.isUnit).mul (mean_frame_unit hv hu)

theorem mean_output_entries (u v w : ℝ) :
    meanOutput u v w = !![((w*u^2+(1-w)*v^2:ℝ):ℂ), ((u*v:ℝ):ℂ);
      ((u*v:ℝ):ℂ), ((w*v^2+(1-w)*u^2:ℝ):ℂ)] := by
  rw [meanOutput,pairField,mean_frame_adjoint]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply] <;>
    simp [meanFrame,bernLaw] <;> ring

end QuantumCommon
