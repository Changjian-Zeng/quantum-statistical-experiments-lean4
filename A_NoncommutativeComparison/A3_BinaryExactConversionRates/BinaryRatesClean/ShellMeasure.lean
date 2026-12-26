import AreaIntegral

noncomputable section

namespace SphereMoments

open Matrix QCert CircleLimits MeasureTheory

theorem shell_change {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {A : Sq D} {f : (D → ℂ) → ℝ} (m : Measurable f)
    (h : Integrable (fun z => f (shellVec z) / quad A (shellVec z) ^ Fintype.card D)
      (shellArea D))
    (e : A.det.re * (∫ z, f (shellVec z) / quad A (shellVec z) ^ Fintype.card D
          ∂shellArea D) = ∫ z, f (direction A (shellVec z)) ∂shellArea D) :
    Integrable (fun z => f z * density A z) (directions D) ∧
      (∫ z, f z * density A z ∂directions D) = ∫ z, f (direction A z) ∂directions D := by
  have q : Continuous (quad A) := by
    unfold quad mulVec dotProduct
    fun_prop
  have left : StronglyMeasurable (fun z => f z * density A z) :=
    (m.mul (measurable_const.div (q.pow (Fintype.card D)).measurable)).stronglyMeasurable
  have right : StronglyMeasurable (fun z => f (direction A z)) :=
    (m.comp (direction_measurable A)).stronglyMeasurable
  have scale (z : D → ℂ) :
      f z * density A z = A.det.re * (f z / quad A z ^ Fintype.card D) := by
    rw [density, mul_div_assoc', mul_comm (f z), mul_div_assoc]
  rw [directions_iff left, directions_eval left, directions_eval right]
  simp_rw [scale]
  exact ⟨h.const_mul _, by rw [integral_const_mul, e]⟩

end SphereMoments

#print axioms SphereMoments.shell_change
