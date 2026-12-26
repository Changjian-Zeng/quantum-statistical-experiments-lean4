import ShearData

noncomputable section
namespace SphereCalculus
open Matrix QCert SphereMoments MeasureTheory WithLp

variable {D : Type} [Fintype D] {x y : D → ℂ}

theorem shear_pair (h : FramePair x y) (a : ℂ) (z : D → ℂ) :
    star x ⬝ᵥ shear x y a z = star x ⬝ᵥ z := by
  rw [shear, dotProduct_add, dotProduct_smul, h.2.1, smul_zero, add_zero]

theorem shear_cancel (h : FramePair x y) (a : ℂ) (z : D → ℂ) :
    shear x y (-a) (shear x y a z) = z := by
  rw [shear, shear_pair h, shear, neg_mul, neg_smul, add_neg_cancel_right]

theorem shear_ne (h : FramePair x y) (a : ℂ) {z : D → ℂ} (n : z ≠ 0) :
    shear x y a z ≠ 0 := by
  intro e
  apply n
  rw [← shear_cancel h a z, e]
  simp [shear]

theorem shear_det [DecidableEq D] (h : FramePair x y) (a : ℂ) :
    ((1 : Sq D) + a • vecMulVec y (star x)).det = 1 := by
  let V : Matrix D Unit ℂ := Matrix.of (fun i _ => a * y i)
  let W : Matrix Unit D ℂ := Matrix.of (fun _ j => star x j)
  have u : V * W = a • vecMulVec y (star x) := by
    ext i j : 1
    simp [Matrix.mul_apply, V, W, vecMulVec_apply, mul_assoc]
  have v : (W * V) default default = 0 := by
    change (star x ⬝ᵥ a • y) = 0
    rw [dotProduct_smul, h.2.1, smul_zero]
  rw [← u, det_one_add_mul_comm, det_unique, Matrix.add_apply, Matrix.one_apply_eq, v, add_zero]

theorem shear_base [DecidableEq D] (h : FramePair x y) (a : ℂ) (F : Space D → ℝ) :
    (∫ z, F (toLp 2 (shear x y a z.ofLp)) ∂baseVol D) = ∫ z, F z ∂baseVol D := by
  let _ := base_haar D
  let A : Sq D := 1 + a • vecMulVec y (star x)
  have d : LinearMap.det (realAction A) = 1 := by
    rw [real_det_normSq, show A.det = 1 from shear_det h a, Complex.normSq_one]
  have ne := d.trans_ne one_ne_zero
  have he : MeasurableEmbedding (realAction A) :=
    ((realAction A).equivOfDetNeZero ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have q (z : Space D) : toLp 2 (shear x y a z.ofLp) = realAction A z := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toLp, realAction_apply]
    unfold A shear
    rw [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    funext i
    change z.ofLp i + a * (star x ⬝ᵥ z.ofLp) * y i =
      z.ofLp i + a * (y i * (star x ⬝ᵥ z.ofLp))
    ring
  simp_rw [q]
  rw [← he.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar _ ne, d, inv_one,
    abs_one, ENNReal.ofReal_one, one_smul]

end SphereCalculus

#print axioms SphereCalculus.shear_pair
#print axioms SphereCalculus.shear_cancel
#print axioms SphereCalculus.shear_ne
#print axioms SphereCalculus.shear_det
#print axioms SphereCalculus.shear_base
