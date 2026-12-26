import WeakPath
import SupportRateMeet
import QuantumCommon.MaskShort

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

def mixedTarget (ρ σ : Sq G) (d : ℝ) : Fin 2 → Sq G :=
  binaryRows (firstMix ρ σ d) σ

omit [DecidableEq G] in
theorem mixed_state (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) : IsQuantumState (mixedTarget ρ σ d i) := by
  fin_cases i
  · exact firstMix_state hr hs hd
  · exact hs

theorem mixed_support (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    LinearMap.range σ.mulVecLin ≤ LinearMap.range (firstMix ρ σ d).mulVecLin := by
  have h : ((Real.exp 0 : ℂ) • firstMix ρ σ d - d • σ).PosSemidef := by
    rw [Real.exp_zero, Complex.ofReal_one, one_smul, firstMix, add_sub_cancel_right]
    exact hr.1.smul (sub_nonneg.mpr hd.2.le)
  have p := range_le_of_scaled_bound (hs.1.smul hd.1.le) (firstMix_state hr hs hd).1 h
  rintro _ ⟨x, rfl⟩
  apply p
  refine ⟨d⁻¹ • x, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_inv_smul₀ hd.1.ne']

theorem mixed_meet (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) : HasMeet (mixedTarget ρ σ d) :=
  meet_of_sub (mixed_state hr hs hd) (mixed_support hr hs hd)

theorem mixed_overlap (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hd : d ∈ Set.Ioo (0 : ℝ) 1) : mixedTarget ρ σ d 0 * mixedTarget ρ σ d 1 ≠ 0 :=
  meet_overlap (mixed_state hr hs hd) (mixed_meet hr hs hd)

end ArcRates
#print axioms ArcRates.mixedTarget
#print axioms ArcRates.mixed_state
#print axioms ArcRates.mixed_support
#print axioms ArcRates.mixed_meet
#print axioms ArcRates.mixed_overlap
