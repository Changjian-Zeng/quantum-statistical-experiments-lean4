import KrausFraction

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert WordFixed WindowBridge Real JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] {P : U → Sq I} {x : U → ℝ} {X : Sq I} {Y : Sq G} {L : Matrix G I ℂ}

theorem kraus_inverse (px : X.PosDef) (py : Y.PosDef) (h : L * X * Lᴴ ≤ Y) :
    Lᴴ * Y⁻¹ * L ≤ X⁻¹ := by
  let R := Lᴴ * Y⁻¹ * L
  have rh : Rᴴ = R := (py.inv.posSemidef.conjTranspose_mul_mul_same L).isHermitian.eq
  have ix : X * X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp px.isUnit)
  have iy : Y * Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp py.isUnit)
  have e : (Y⁻¹ * L)ᴴ * Y * (Y⁻¹ * L) = R := by
    rw [conjTranspose_mul, py.inv.isHermitian.eq, Matrix.mul_assoc _ Y,
      ← Matrix.mul_assoc Y, iy, Matrix.one_mul]
  have a := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (Y⁻¹ * L)
  rw [Matrix.mul_sub, Matrix.sub_mul, e] at a
  have b : (R - R * X * R).PosSemidef := by
    simpa only [R, conjTranspose_mul, py.inv.isHermitian.eq, Matrix.mul_assoc] using a
  have c := px.posSemidef.conjTranspose_mul_mul_same (X⁻¹ - R)
  rw [conjTranspose_sub, px.inv.isHermitian.eq, rh, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, mul_eq_one_comm.mp ix, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_assoc R X X⁻¹, ix, Matrix.mul_one] at c
  apply Matrix.le_iff.mpr
  change (X⁻¹ - R).PosSemidef
  convert c.add b using 1
  abel

theorem angle_fraction (p : AtSpectrum X x P) (pt : ∑ i, P i = 1) (hx : X.PosSemidef)
    (s : ℝ) : atAnglePower X (2 * s) = binEval P (fun i => x i ^ s) ∧
    (atAnglePower X (2 * s)).PosDef ∧
    (atAnglePower X (2 * s))⁻¹ = atAnglePower X (-2 * s) := by
  have eq (z : ℝ) : atAnglePower X (2 * z) = binEval P (fun i => x i ^ z) := by
    rw [p.power hx]
    simp only [atAngleEval, show 2 * z / 2 = z by ring, Complex.coe_smul, binEval]
  refine ⟨eq s, ?_, ?_⟩
  · rw [eq]
    exact eval_definite (fun i => (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg) pt
      (fun i => rpow_pos_of_pos (p.pos i) _)
  · rw [eq, show -2 * s = 2 * (-s) by ring, eq]
    apply Matrix.inv_eq_right_inv
    rw [spectral_mul ⟨p.herm, p.idem, p.orth, pt⟩]
    have f (i : U) : x i ^ s * x i ^ (-s) = 1 := by
      rw [← rpow_add (p.pos i), add_neg_cancel, rpow_zero]
    simpa only [binEval, f, one_smul] using pt

end ArcOrder
#print axioms ArcOrder.kraus_inverse
#print axioms ArcOrder.angle_fraction
