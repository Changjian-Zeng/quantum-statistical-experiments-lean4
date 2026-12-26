import CircleData

noncomputable section
namespace CircleLimits
open Matrix Real QCert JointGrid TraceStates CongruentForms PeakForms ExteriorPowers
open scoped Kronecker

theorem scalar_reindex {D : Type} [Fintype D] [DecidableEq D] (A : Sq D) (a : ℝ) :
    (a • (1 : Sq Unit)) ⊗ₖ A =
      permute (Equiv.punitProd D) * (a • A) * (permute (Equiv.punitProd D))ᴴ := by
  rw [permute_sandwich, smul_kronecker]
  ext ⟨u, i⟩ ⟨v, j⟩ : 1
  rw [submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, kronecker_apply,
    Subsingleton.elim u v, Matrix.one_apply_eq, one_mul]
  rfl

theorem scale_of_scalar {L : Type} [Fintype L] {c : L → ℝ}
    {N : ∀ W : Packet L, Sq W.D} (n : Compatible N)
    (s : ∀ y, N (scalarInput y) = exp (slope (degreePart c) y) • (1 : Sq Unit))
    (W : Packet L) (t : L → ℝ) (h : ∀ l, 0 < t l) :
    N (stretchBy t h W) = weightFactor c t • N W := by
  let y := fun l => log (t l)
  let P : Matrix (Unit × W.D) W.D ℂ := permute (Equiv.punitProd W.D)
  have iso : Pᴴ * P = 1 := permute_iso _
  have link : Links ((scalarInput y).prod W) (stretchBy t h W) P := by
    intro l
    change P * (t l • W.val l) = ((exp (log (t l)) • (1 : Sq Unit)) ⊗ₖ W.val l) * P
    rw [exp_log (h l), scalar_reindex, Matrix.mul_assoc _ (permute _)ᴴ, iso, Matrix.mul_one]
  have e : exp (slope (degreePart c) y) = weightFactor c t := by
    rw [weight_exp c h, slope]
    simp only [y, mul_comm]
  rw [← compatible_corner n link iso, compatible_product n, s, e]
  change Pᴴ * ((weightFactor c t • (1 : Sq Unit)) ⊗ₖ N W) * P = _
  rw [scalar_reindex, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul,
    Matrix.mul_assoc, iso, Matrix.mul_one]

end CircleLimits

#print axioms CircleLimits.scalar_reindex
#print axioms CircleLimits.scale_of_scalar
