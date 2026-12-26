import ResidualData

noncomputable section

namespace SphereMoments

open Matrix CircleLimits MeasureTheory

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

theorem residual_measurable (b : Continuous B) (x : D → ℂ) (t : ℝ)
    (m : ℕ) (j k : (Fin m → D) → ℂ) : Measurable (residual B x t m j k) := by
  unfold residual amplitude drift bend height axisCoord dotProduct wordVector
  fun_prop

theorem static_integrable [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (x : D → ℂ) (m : ℕ)
    (j k : (Fin m → D) → ℂ) : Integrable (residual B x 0 m j k) (directions D) := by
  have ht (a : ℝ) : height a 0 = 1 := by simp [height]
  have hd : Continuous (fun z => drift (Fintype.card D) (axisCoord x z) 0) := by
    simp only [drift, ht, div_one]
    unfold axisCoord dotProduct
    fun_prop
  have hb : Continuous (fun z => bend (Fintype.card D) (axisCoord x z) 0) := by
    simp only [bend, ht, one_pow, div_one]
    unfold axisCoord dotProduct
    fun_prop
  have hw : Continuous (fun z : D → ℂ => wordVector z m) := by
    unfold wordVector
    fun_prop
  have hj : Continuous (fun z => k + (drift (Fintype.card D) (axisCoord x z) 0 : ℂ) • j) :=
    continuous_const.add ((Complex.continuous_ofReal.comp hd).smul continuous_const)
  have ha := ((hj.star.dotProduct hw).norm.pow 2)
  have hc := (((continuous_const (y := star j)).dotProduct hw).norm.pow 2)
  refine shell_int fun z v => ?_
  have ne := pow_ne_zero m (p z v).ne'
  exact (ha.continuousAt.div (b.pow m).continuousAt ne).sub
    (hb.continuousAt.mul (hc.continuousAt.div (b.pow m).continuousAt ne))

end SphereMoments

#print axioms SphereMoments.residual_measurable
#print axioms SphereMoments.static_integrable
