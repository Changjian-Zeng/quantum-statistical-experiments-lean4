import ShiftedWord
import SymmetricRoot
import DirectionScale
import DirectionRoot
import FrameIntegral

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open MeasureTheory
variable [Fintype D] [DecidableEq D] 

def direction (A : Sq D) (z : D → ℂ) : D → ℂ :=
  normalFactor A z • shifted A z

structure AngularLaw (μ : Measure (D → ℂ)) : Prop where
  unit : ∀ᵐ z ∂μ, star z ⬝ᵥ z = 1
  integrable : ∀ m, 0 < m → ∀ a b,
    Integrable (fun z => wordVector z m a * star (wordVector z m b)) μ
  frame : ∀ m, 0 < m → ∀ a b,
    (sizeAt D m : ℂ) * (∫ z, wordVector z m a * star (wordVector z m b) ∂μ) =
      (symColumn D m * (symColumn D m)ᴴ) a b
  change : ∀ (A : Sq D), A.PosDef → ∀ f : (D → ℂ) → ℝ, Measurable f →
    Integrable (fun z => f (direction A z)) μ →
      Integrable (fun z => f z * density A z) μ ∧
        (∫ z, f z * density A z ∂μ) = ∫ z, f (direction A z) ∂μ

theorem direction_ratio {A : Sq D} (h : A.PosDef) {z : D → ℂ}
    (u : star z ⬝ᵥ z = 1) (m : ℕ) (j : (Fin m → D) → ℂ) :
    amplitude (direction A z) m j / quad A (direction A z)^m =
      amplitude z m (tensorPowerMat (CFC.sqrt (A⁻¹)) m *ᵥ j) := by
  rw [direction, direction_scale A (shifted_quad h u) (normal_pos h u), shifted]
  exact shifted_word (CFC.sqrt_nonneg (A⁻¹)).posSemidef.isHermitian z m j

omit [DecidableEq D] in
theorem ratio_measurable (A : Sq D) (m : ℕ) (j : (Fin m → D) → ℂ) :
    Measurable (fun z => amplitude z m j / quad A z ^ m) := by
  have v : Continuous (fun z : D → ℂ => amplitude z m j) := by
    unfold amplitude dotProduct wordVector
    fun_prop
  have q : Continuous (fun z => quad A z) := by
    unfold quad mulVec dotProduct
    fun_prop
  exact v.measurable.div (q.pow m).measurable

theorem sphere_of_angular {μ : Measure (D → ℂ)} (s : AngularLaw μ) : SphereLaw μ := by
  refine ⟨s.unit,?_⟩
  intro A h m p j v
  let f := fun z => amplitude z m j / quad A z ^ m
  let k := tensorPowerMat (CFC.sqrt (A⁻¹)) m *ᵥ j
  obtain ⟨ki,ke⟩ := frame_integral (s.integrable m p) (s.frame m p)
    (symmetric_shift (CFC.sqrt (A⁻¹)) v)
  have eq : (fun z => f (direction A z)) =ᵐ[μ] (fun z => amplitude z m k) :=
    s.unit.mono fun z u => direction_ratio h u m j
  obtain ⟨fi,fe⟩ := s.change A h f (ratio_measurable A m j) (ki.congr eq.symm)
  refine ⟨fi,?_⟩
  rw [← root_component h]
  exact ke.trans (congrArg (sizeAt D m * ·) ((integral_congr_ae eq).symm.trans fe.symm))

end CircleLimits
#print axioms CircleLimits.direction
#print axioms CircleLimits.AngularLaw
#print axioms CircleLimits.direction_ratio
#print axioms CircleLimits.ratio_measurable
#print axioms CircleLimits.sphere_of_angular
