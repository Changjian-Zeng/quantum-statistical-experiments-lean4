import ResidualData

noncomputable section

namespace SphereMoments

open Matrix CircleLimits MeasureTheory

variable {D : Type} [Fintype D]

def wordEval (m : ℕ) (j : (Fin m → D) → ℂ) : C(D → ℂ, ℂ) where
  toFun z := star j ⬝ᵥ wordVector z m
  continuous_toFun := by
    unfold wordVector dotProduct
    fun_prop

def driftEval (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) : C(D → ℂ, ℂ) where
  toFun z := drift (Fintype.card D) (axisCoord x z) 0 • wordEval m j z
  continuous_toFun := by
    have hd : Continuous (fun z => drift (Fintype.card D) (axisCoord x z) 0) := by
      have ht (a : ℝ) : height a 0 = 1 := by simp [height]
      simp only [drift, ht, div_one]
      unfold axisCoord dotProduct
      fun_prop
    exact hd.smul (wordEval m j).continuous

def bendValue (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ)
    (z : D → ℂ) : ℝ :=
  bend (Fintype.card D) (axisCoord x z) 0 * (amplitude z m j / B z ^ m)

theorem static_point (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (j k : (Fin m → D) → ℂ)
    (z : D → ℂ) :
    residual B x 0 m j (-k) z =
      ‖(driftEval x m j - wordEval m k) z‖ ^ 2 / B z ^ m - bendValue B x m j z := by
  have e : star (-k + (drift (Fintype.card D) (axisCoord x z) 0 : ℂ) • j) ⬝ᵥ wordVector z m =
      (driftEval x m j - wordEval m k) z := by
    rw [star_add, star_neg, star_smul, add_dotProduct, neg_dotProduct, smul_dotProduct,
      Complex.star_def, Complex.conj_ofReal, Complex.coe_smul, add_comm, ← sub_eq_add_neg]
    rfl
  rw [residual, amplitude, e, bendValue]

theorem bend_int [Nonempty D] {B : (D → ℂ) → ℝ} (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (x : D → ℂ) (m : ℕ)
    (j : (Fin m → D) → ℂ) : Integrable (bendValue B x m j) (directions D) := by
  have hb : Continuous (fun z => bend (Fintype.card D) (axisCoord x z) 0) := by
    have ht (a : ℝ) : height a 0 = 1 := by simp [height]
    simp only [bend, ht, one_pow, div_one]
    unfold axisCoord dotProduct
    fun_prop
  refine shell_int fun z v => ?_
  exact hb.continuousAt.mul (((wordEval m j).continuous.norm.pow 2).continuousAt.div
    (b.pow m).continuousAt (pow_ne_zero m (p z v).ne'))

end SphereMoments

#print axioms SphereMoments.wordEval
#print axioms SphereMoments.driftEval
#print axioms SphereMoments.bendValue
#print axioms SphereMoments.static_point
#print axioms SphereMoments.bend_int
