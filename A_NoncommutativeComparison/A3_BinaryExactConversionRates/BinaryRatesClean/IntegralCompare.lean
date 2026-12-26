import ReadMatrix

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereMoments
variable {f g h u v w : (Unit → ℂ) → ℝ}
theorem compare_step (t r : ℝ) (af : Integrable f (directions Unit))
    (ag : Integrable g (directions Unit)) (ah : Integrable h (directions Unit))
    (au : Integrable u (directions Unit)) (av : Integrable v (directions Unit))
    (aw : Integrable w (directions Unit))
    (e : ∀ z, f z + r * (g z + h z - 2 * u z) ≤ g z - 2*t * v z + t * w z) :
    (∫ z, f z ∂directions Unit) + r * ((∫ z, g z ∂directions Unit) +
      (∫ z, h z ∂directions Unit) - 2 * ∫ z, u z ∂directions Unit) ≤
      (∫ z, g z ∂directions Unit) - 2*t * (∫ z, v z ∂directions Unit) +
        t * ∫ z, w z ∂directions Unit := by
  rw [← integral_const_mul,← integral_add' ag ah,← integral_sub' (ag.add ah) (au.const_mul _),
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_sub' ag (av.const_mul _),
    ← integral_add af (((ag.add ah).sub (au.const_mul _)).const_mul _),
    ← integral_add (ag.sub (av.const_mul _)) (aw.const_mul _)]
  exact integral_mono (af.add (((ag.add ah).sub (au.const_mul _)).const_mul _))
    ((ag.sub (av.const_mul _)).add (aw.const_mul _)) e

end CircleRead
#print axioms CircleRead.compare_step
