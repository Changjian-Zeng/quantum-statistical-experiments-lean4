import MeasuredBound

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

def originPair (Φ : CPTPMap ι ο) (Z : Matrix ι ι ℂ)
    (G : Fin Φ.krausLen → Matrix ο ι ℂ) : ℝ :=
  ∑ j, (G j * (Φ.kraus j * Z)ᴴ).trace.re

theorem origin_trace (Φ : CPTPMap ι ο) (Z R : Matrix ι ι ℂ) (hz : Z * Zᴴ = R)
    (X : Matrix ο ο ℂ) (Y : Matrix ι ι ℂ)
    (G : Fin Φ.krausLen → Matrix ο ι ℂ)
    (step : ∀ j, G j = X * Φ.kraus j * Z + Φ.kraus j * Y * Z) :
    originPair Φ Z G = evaluation (Φ.apply R) X + evaluation R Y := by
  have eq (j) : G j * (Φ.kraus j * Z)ᴴ =
      X * (Φ.kraus j * R * (Φ.kraus j)ᴴ) + Φ.kraus j * (Y * R) * (Φ.kraus j)ᴴ := by
    rw [step j,conjTranspose_mul,Matrix.add_mul,← Matrix.mul_assoc _ Zᴴ,
      ← Matrix.mul_assoc _ Zᴴ,Matrix.mul_assoc _ Z,Matrix.mul_assoc _ Z,hz]
    simp only [Matrix.mul_assoc]
  have out : (∑ j, G j * (Φ.kraus j * Z)ᴴ) =
      X * Φ.apply R + Φ.apply (Y * R) := by
    simp only [eq,Finset.sum_add_distrib,CPTPMap.apply,CPMap.apply,Matrix.mul_sum]
  unfold originPair evaluation
  rw [← Complex.re_sum,← trace_sum,out,trace_add,Φ.apply_trace,trace_mul_comm X,
    trace_mul_comm Y,Complex.add_re]

theorem trace_difference (Φ : CPTPMap ι ο) (Z R : Matrix ι ι ℂ) (hz : Z * Zᴴ = R)
    (T S : Matrix ο ο ℂ) (M : Matrix ο ο ℂ) (L : Matrix ι ι ℂ)
    (G : Fin Φ.krausLen → Matrix ο ι ℂ)
    (step : ∀ j, G j = (cfc Real.log T - M) * Φ.kraus j * Z +
      Φ.kraus j * (L - cfc Real.log R) * Z) :
    originPair Φ Z G = evaluation (Φ.apply R) (cfc Real.log T - cfc Real.log S) -
      (evaluation (Φ.apply R) (M - cfc Real.log S) +
        evaluation R (cfc Real.log R - L)) := by
  rw [origin_trace Φ Z R hz _ _ _ step]
  simp only [evaluation,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def traceDeficit (Φ : CPTPMap ι ο) (R : Matrix ι ι ℂ) (S : Matrix ο ο ℂ)
    (M : Ω → Matrix ο ο ℂ) (L : Ω → Matrix ι ι ℂ) (y : Ω) : ℝ :=
  evaluation (Φ.apply R) (M y - cfc Real.log S) + evaluation R (cfc Real.log R - L y)

theorem averaged_trace (Φ : CPTPMap ι ο) (Z R : Matrix ι ι ℂ) (hz : Z * Zᴴ = R)
    (T S : Matrix ο ο ℂ) (M : Ω → Matrix ο ο ℂ) (L : Ω → Matrix ι ι ℂ)
    (G : Ω → Fin Φ.krausLen → Matrix ο ι ℂ) (V : Ω → ℝ)
    (step : ∀ᵐ y ∂μ, ∀ j, G y j = (cfc Real.log T - M y) * Φ.kraus j * Z +
      Φ.kraus j * (L y - cfc Real.log R) * Z)
    (pair : ∀ᵐ y ∂μ, 2 * V y = -originPair Φ Z (G y))
    (hi : Integrable (traceDeficit Φ R S M L) μ) :
    2 * (∫ y, V y ∂μ) = (∫ y, traceDeficit Φ R S M L y ∂μ) -
      evaluation (Φ.apply R) (cfc Real.log T - cfc Real.log S) := by
  have agree : (fun y => 2 * V y) =ᵐ[μ] fun y => traceDeficit Φ R S M L y -
      evaluation (Φ.apply R) (cfc Real.log T - cfc Real.log S) := by
    filter_upwards [step,pair] with y hs hp
    rw [hp,trace_difference Φ Z R hz T S (M y) (L y) (G y) hs,neg_sub]
    rfl
  rw [← integral_const_mul,integral_congr_ae agree,integral_sub hi (integrable_const _)]
  simp

end LieMemory
