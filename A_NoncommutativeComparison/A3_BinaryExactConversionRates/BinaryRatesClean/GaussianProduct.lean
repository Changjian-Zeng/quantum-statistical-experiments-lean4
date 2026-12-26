import SphereBase
import ComplexMoment
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace SphereMoments
open CircleLimits CongruentForms MeasureTheory WithLp

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem gaussian_split (a b : Fin m → D) (z : Space D) :
    (Real.exp (-‖z‖^2) : ℂ) * (wordVector z.ofLp m a * star (wordVector z.ofLp m b)) =
      ∏ i, (Real.exp (-‖z.ofLp i‖^2) : ℂ) *
        (z.ofLp i ^ wordType a i * star (z.ofLp i ^ wordType b i)) := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod,
    wordVector, wordVector, word_prod, word_prod]
  simp only [RCLike.star_def, map_prod, Finset.prod_mul_distrib]

theorem gaussian_product (a b : Fin m → D) :
    Integrable (fun z : Space D => (Real.exp (-‖z‖^2) : ℂ) *
      (wordVector z.ofLp m a * star (wordVector z.ofLp m b))) (baseVol D) ∧
    (∫ z : Space D, (Real.exp (-‖z‖^2) : ℂ) *
      (wordVector z.ofLp m a * star (wordVector z.ofLp m b)) ∂baseVol D) =
      if wordType a = wordType b then
        (Real.pi : ℂ)^Fintype.card D * ∏ i, ((wordType a i).factorial : ℂ) else 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (D → ℂ)).symm
  let f := fun z : Space D => (Real.exp (-‖z‖^2) : ℂ) *
    (wordVector z.ofLp m a * star (wordVector z.ofLp m b))
  let g := fun i (z : ℂ) => (Real.exp (-‖z‖^2) : ℂ) *
    (z ^ wordType a i * star (z ^ wordType b i))
  have em : AEMeasurable e volume := e.toContinuousLinearEquiv.continuous.aemeasurable
  have fc : Continuous f := by
    unfold f wordVector
    fun_prop
  have fm : AEStronglyMeasurable f (Measure.map e volume) := fc.aestronglyMeasurable
  have split : f ∘ e = fun z => ∏ i, g i (z i) := funext fun z => gaussian_split a b (e z)
  constructor
  · apply (integrable_map_measure fm em).mpr
    rw [split]
    exact Integrable.fintype_prod (f := g) (μ := fun _ => volume)
      (fun i => plane_integrable (wordType a i) (wordType b i))
  · refine (integral_map em fm).trans ?_
    change (∫ z : D → ℂ, (f ∘ e) z) = _
    rw [split, integral_fintype_prod_volume_eq_prod (E := fun _ => ℂ) g]
    by_cases h : wordType a = wordType b
    · rw [ite_eq_left h]
      simp only [g, ← h, plane_diagonal, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (plane_offdiag hi)

end SphereMoments

#print axioms SphereMoments.gaussian_split
#print axioms SphereMoments.gaussian_product
