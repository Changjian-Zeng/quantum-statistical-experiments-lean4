import CompatibleFrame

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid PeakForms QCert Matrix BlockDiagMemory
open scoped Kronecker

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem compatible_corner (m : Compatible M) {X Y : Packet L} {U : Matrix X.D Y.D ℂ}
    (t : Links X Y U) (i : Uᴴ * U = 1) : Uᴴ * M X * U = M Y := by
  rw [Matrix.mul_assoc, ← compatible_frame m t i, ← Matrix.mul_assoc, i, Matrix.one_mul]

theorem square_reindex {D : Type} [Fintype D] [DecidableEq D] (A : Sq D) :
    tensorPowerMat A 2 =
      permute (finTwoArrowEquiv D) * (A ⊗ₖ A) * (permute (finTwoArrowEquiv D))ᴴ := by
  rw [permute_sandwich]
  ext x y : 1
  rw [tensorPowerMat_apply, Fin.prod_univ_two]
  rfl

theorem compatible_square (m : Compatible M) (Z : Packet L) :
    M (Z.prod Z) = M Z ⊗ₖ M Z := by
  let P := permute (finTwoArrowEquiv Z.D)
  have iso : Pᴴ * P = 1 := permute_iso _
  have t : Links (Z.tensor 2) (Z.prod Z) P := by
    intro j
    change P * (Z.val j ⊗ₖ Z.val j) = tensorPowerMat (Z.val j) 2 * P
    rw [square_reindex, Matrix.mul_assoc _ (permute _)ᴴ, iso, Matrix.mul_one]
  rw [← compatible_corner m t iso, m.tensor]
  change Pᴴ * tensorPowerMat (M Z) 2 * P = _
  rw [square_reindex, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul,
    Matrix.mul_assoc, iso, Matrix.mul_one]

theorem compatible_product (m : Compatible M) (X Y : Packet L) :
    M (X.prod Y) = M X ⊗ₖ M Y := by
  let Z := X.sum Y
  let U : Matrix (X.D ⊕ Y.D) X.D ℂ := fromRows 1 0
  let V : Matrix (X.D ⊕ Y.D) Y.D ℂ := fromRows 0 1
  have iu : Uᴴ * U = 1 := by
    simp [U, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have iv : Vᴴ * V = 1 := by
    simp [V, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have tu : Links Z X U := by
    intro j
    change U * X.val j = fromBlocks (X.val j) 0 0 (Y.val j) * U
    simp [U, fromRows_mul, fromBlocks_mul_fromRows]
  have tv : Links Z Y V := by
    intro j
    change V * Y.val j = fromBlocks (X.val j) 0 0 (Y.val j) * V
    simp [V, fromRows_mul, fromBlocks_mul_fromRows]
  have it : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, iu, iv, one_kronecker_one]
  rw [← compatible_corner m (tu.prod tv) it, compatible_square m]
  change (U ⊗ₖ V)ᴴ * ((show Sq (X.D ⊕ Y.D) from M Z) ⊗ₖ
    (show Sq (X.D ⊕ Y.D) from M Z)) * (U ⊗ₖ V) = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg₂ (fun A : Sq X.D => fun B : Sq Y.D => A ⊗ₖ B)
    (compatible_corner m tu iu) (compatible_corner m tv iv)

end ExteriorPowers

#print axioms ExteriorPowers.compatible_corner
#print axioms ExteriorPowers.square_reindex
#print axioms ExteriorPowers.compatible_square
#print axioms ExteriorPowers.compatible_product
