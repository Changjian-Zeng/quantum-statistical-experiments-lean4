import StripWeight
import NormalKernel

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter BlockDiagMemory
open scoped ComplexConjugate MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d k n m : ℕ} {a b : ℝ} {Ω : Type}
  {W G H J K : BoundaryCircle → Space d}

theorem StripPair.unique (u : StripPair W G H a b) (v : StripPair W J K a b) :
    (∀ᵐ t ∂circleLaw, J t = G t) ∧ ∀ z, stripMatrix J z = stripMatrix G z := by
  have eg : (diskMatrix G 0)ᵀ = 1 := by
    have h := u.origin.1
    rw [stripMatrix,stripCoordinate_zero] at h
    rw [h,transpose_one]
  have ej : (diskMatrix J 0)ᵀ = 1 := by
    have h := v.origin.1
    rw [stripMatrix,stripCoordinate_zero] at h
    rw [h,transpose_one]
  obtain ⟨h,e⟩ := unique_centered u.transposed v.transposed eg ej
  exact ⟨h.mono fun _ ht => Matrix.transpose_injective ht,
    fun z => Matrix.transpose_injective (e (stripCoordinate z))⟩

structure LineData (d : ℕ) where
  P : ℝ → Space d
  a : ℝ
  b : ℝ
  hm : Measurable P
  ha : 0 < a
  hb : 0 < b
  lo : ∀ u, a • (1 : Space d) ≤ P u
  up : ∀ u, P u ≤ b • (1 : Space d)

theorem LineData.solution (x : LineData d) :
    ∃ G H, StripPair (circleData x.P) G H (min 1 (min x.a x.b⁻¹)) (max 1 (max x.b x.a⁻¹)) := by
  obtain ⟨G,H,h,_⟩ := strip_from_line x.hm x.ha x.hb x.lo x.up
  exact ⟨G,H,h⟩

def LineData.forward (x : LineData d) := x.solution.choose
def LineData.backward (x : LineData d) := x.solution.choose_spec.choose

theorem LineData.pair (x : LineData d) :
    StripPair (circleData x.P) x.forward x.backward
      (min 1 (min x.a x.b⁻¹)) (max 1 (max x.b x.a⁻¹)) :=
  x.solution.choose_spec.choose_spec

def lineField (S : Ω → LineData d) (y : Ω) := stripMatrix (S y).forward

theorem line_normalized (S : Ω → LineData d) : normalizedField (lineField S) :=
  fun y => ⟨(S y).pair.origin.1,((S y).pair.forward 0 (by simp)).differentiableAt⟩

theorem line_hermitian (S : Ω → LineData d) (y : Ω) :
    (doubledField (lineField S) y).IsHermitian := by
  have h : star (deriv (lineField S y) 0) = deriv (lineField S y) 0 := (S y).pair.hermitian
  change star ((2:ℂ) • deriv (lineField S y) 0) = _
  rw [star_smul,h,star_ofNat]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem line_mean (S : Ω → LineData d) (μ : Measure Ω) :
    (∫ y, doubledField (lineField S) y ∂μ).IsHermitian := by
  change (starL' ℝ : Space d ≃L[ℝ] Space d) (∫ y, doubledField (lineField S) y ∂μ) = _
  rw [← ContinuousLinearEquiv.integral_comp_comm]
  exact integral_congr_ae (Eventually.of_forall fun y => (line_hermitian S y).eq)

theorem line_average [NeZero d] [IsProbabilityMeasure μ]
    (S : Ω → LineData d) (U : Ω → LineData k)
    {Φ : CPTPMap (Word d n × Fin k) (Word d m × Fin k)} {ω : Space k}
    (hω : IsFaithfulState ω) (le : m ≤ n)
    (hi : Integrable (doubledField (lineField S)) μ)
    (fixed : auxMarginal (Φ.apply (jointState n
      (gibbs (∫ y, doubledField (lineField S) y ∂μ)) ω)) = ω) :
    let X := ∫ y, doubledField (lineField S) y ∂μ
    let D := traceDeficit Φ (jointState n (gibbs X) ω) (jointState m (gibbs X) ω)
      (twiceAtZero ∘ realProduct m (lineField S) (lineField U))
      (twiceAtZero ∘ realProduct n (lineField S) (lineField U))
    Integrable D μ ∧ (∫ y, D y ∂μ) = ((n-m:ℕ):ℝ)*logOffset X :=
  real_average (Φ := Φ) (line_normalized S) (line_normalized U)
    (gibbs_faithful (line_mean S μ)) hω fixed hi (gibbs_log (line_mean S μ)) le

end LieMemory
