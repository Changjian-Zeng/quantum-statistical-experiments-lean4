import PinchPower

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I D O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] {s : ℝ} {X : Sq D} {Z : Sq O}

theorem mass_blocks (hx : X.PosSemidef) (hz : Z.PosSemidef) (p : ℝ) :
    massPower (fromBlocks X 0 0 Z) p = fromBlocks (massPower X p) 0 0 (massPower Z p) := by
  let U : Matrix (D ⊕ O) D ℂ := fromRows 1 0
  let V : Matrix (D ⊕ O) O ℂ := fromRows 0 1
  have one : fromCols U V = 1 := by
    ext (i|i) (j|j) : 1 <;> simp [U, V, Matrix.one_apply]
  have a : U * X = fromBlocks X 0 0 Z * U := by
    simp [U, fromRows_mul, fromBlocks_mul_fromRows]
  have b : V * Z = fromBlocks X 0 0 Z * V := by
    simp [V, fromRows_mul, fromBlocks_mul_fromRows]
  have h : (fromBlocks X 0 0 Z).PosSemidef := blk_posSemidef hx hz
  conv_lhs => rw [← Matrix.mul_one (massPower _ _), ← one, Matrix.mul_fromCols,
    ← mass_intertwine hx h a p, ← mass_intertwine hz h b p]
  simp only [U, V, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  ext (i|i) (j|j) : 1 <;> rfl

theorem powSum_blocks (hx : X.PosSemidef) (hz : Z.PosSemidef) (s : ℝ) :
    powSum s (fromBlocks X 0 0 Z) = powSum s X + powSum s Z := by
  unfold powSum
  rw [mass_blocks hx hz, ← Complex.add_re]
  exact congrArg Complex.re (blk_trace _ _)

theorem powSum_permute (e : I ≃ D) (hx : X.PosSemidef) (s : ℝ) :
    powSum s (X.submatrix e e) = powSum s X := by
  have a : permute e * X = X.submatrix e e * permute e := by
    rw [← permute_sandwich, Matrix.mul_assoc _ (permute e)ᴴ, permute_iso, Matrix.mul_one]
  have h := mass_intertwine hx (hx.submatrix e) a ((1-s)⁻¹)
  have g := congrArg (fun T : Matrix I D ℂ => (T * (permute e)ᴴ).trace) h
  rw [Matrix.trace_mul_cycle, permute_iso, Matrix.one_mul, Matrix.mul_assoc,
    permute_coiso, Matrix.mul_one] at g
  exact congrArg Complex.re g.symm

theorem powSum_nonneg (hx : X.PosSemidef) (s : ℝ) : 0 ≤ powSum s X := by
  obtain ⟨P,v,h,t,hv,e⟩ := unit_spectrum hx
  rw [powSum, ← e, mass_eval h hv, eval_unit_trace t]
  exact Finset.sum_nonneg fun i _ => rpow_nonneg (hv i) _

theorem powSum_zero (D : Type) [Fintype D] [DecidableEq D] (hu : s < 1) :
    powSum s (0 : Sq D) = 0 := by
  rw [powSum, ← mass_step_pos Matrix.PosSemidef.zero (inv_pos.mpr (sub_pos.mpr hu)),
    Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

theorem signed_gauge_iff (hx : X.PosSemidef) (hz : Z.PosSemidef) (hu : s < 1) :
    Signed s (gauge s X) (gauge s Z) ↔ Signed s (powSum s X) (powSum s Z) := by
  have e : 0 < (1:ℝ) / ((1-s)⁻¹) := div_pos one_pos (inv_pos.mpr (sub_pos.mpr hu))
  have a := powSum_nonneg hx s
  have b := powSum_nonneg hz s
  change Signed s ((powSum s X) ^ ((1:ℝ) / ((1-s)⁻¹)))
    ((powSum s Z) ^ ((1:ℝ) / ((1-s)⁻¹))) ↔ _
  simp only [Signed, rpow_le_rpow_iff a b e, rpow_le_rpow_iff b a e]

end JointLift

#print axioms JointLift.mass_blocks
#print axioms JointLift.powSum_blocks
#print axioms JointLift.powSum_permute
#print axioms JointLift.powSum_nonneg
#print axioms JointLift.powSum_zero
#print axioms JointLift.signed_gauge_iff
