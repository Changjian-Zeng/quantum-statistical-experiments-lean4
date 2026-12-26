import JointEmbedding
import GibbsCommutant

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d f : ℕ} {X X' : Space d} {Y Y' : Space f}

def joinHom (d f : ℕ) : Space d × Space f →+* Space (d+f) where
  toFun A := joinBlock A.1 A.2
  map_one' := joinBlock_one
  map_zero' := joinBlock_zero
  map_add' _ _ := joinBlock_add _ _ _ _
  map_mul' _ _ := joinBlock_mul _ _ _ _

theorem joinBlock_exp (X : Space d) (Y : Space f) :
    joinBlock (exp X) (exp Y) = exp (joinBlock X Y) := by
  let _ : NormedAlgebra ℚ (Space d) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Space f) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Space (d+f)) := .restrictScalars ℚ ℂ _
  have h : Continuous (joinHom d f) := (joinLinear d f).continuous_of_finiteDimensional
  have z := NormedSpace.map_exp (joinHom d f) h (X,Y)
  change joinBlock (exp (X,Y)).1 (exp (X,Y)).2 = exp (joinBlock X Y) at z
  rw [Prod.fst_exp,Prod.snd_exp] at z
  exact z

theorem joinBlock_turn (X : Space d) (Y : Space f) (u : ℝ) :
    joinBlock (turn X u) (turn Y u) = turn (joinBlock X Y) u := by
  unfold turn
  rw [joinBlock_exp,joinBlock_smul,joinBlock_smul,joinBlock_smul]

theorem joinBlock_log_self (X : Space d) (Y : Space f) :
    (joinBlock (anchor X) (anchor Y)).IsHermitian :=
  joinBlock_hermitian.mpr ⟨cfc_predicate Real.log _,cfc_predicate Real.log _⟩

theorem joinBlock_exp_log (hx : X.PosDef) (hy : Y.PosDef) :
    exp (joinBlock (anchor X) (anchor Y)) = joinBlock X Y := by
  change exp (joinBlock (CFC.log X) (CFC.log Y)) = _
  rw [← joinBlock_exp,CFC.exp_log _ hx.isStrictlyPositive,CFC.exp_log _ hy.isStrictlyPositive]

theorem joinBlock_posDef (hx : X.PosDef) (hy : Y.PosDef) : (joinBlock X Y).PosDef := by
  rw [← joinBlock_exp_log hx hy]
  exact exp_positive (joinBlock_log_self _ _)

theorem joinBlock_anchor (hx : X.PosDef) (hy : Y.PosDef) :
    joinBlock (anchor X) (anchor Y) = anchor (joinBlock X Y) := by
  rw [← joinBlock_exp_log hx hy]
  exact (CFC.log_exp _ (show IsSelfAdjoint _ from joinBlock_log_self X Y)).symm

theorem joinBlock_power (hx : X.PosDef) (hy : Y.PosDef) (r : ℝ) :
    joinBlock (cfc (fun t : ℝ => t ^ r) X) (cfc (fun t : ℝ => t ^ r) Y) =
      cfc (fun t : ℝ => t ^ r) (joinBlock X Y) := by
  rw [← scaled_log_exp hx.isStrictlyPositive,← scaled_log_exp hy.isStrictlyPositive,
    ← scaled_log_exp (joinBlock_posDef hx hy).isStrictlyPositive,joinBlock_exp,joinBlock_smul]
  exact congrArg (fun Z => exp (r • Z)) (joinBlock_anchor hx hy)

theorem relative_posDef (hx : X.PosDef) (hx' : X'.PosDef) :
    let U := cfc (fun t : ℝ => t ^ (-(1:ℝ)/2)) X
    (U * X' * U).PosDef := by
  intro U
  have hu : IsStrictlyPositive U := by
    rw [show U = CFC.rpow X (-(1:ℝ)/2) from
      (CFC.rpow_eq_cfc_real hx.isStrictlyPositive.nonneg).symm]
    exact IsStrictlyPositive.rpow _ _ hx.isStrictlyPositive
  have ht := hx'.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu.isUnit)
  rwa [show Uᴴ = U from hu.isSelfAdjoint] at ht

theorem joinBlock_direction (hx : X.PosDef) (hx' : X'.PosDef)
    (hy : Y.PosDef) (hy' : Y'.PosDef) :
    joinBlock (direction X X') (direction Y Y') =
      direction (joinBlock X Y) (joinBlock X' Y') := by
  have h := joinBlock_anchor (relative_posDef hx hx') (relative_posDef hy hy')
  rw [joinBlock_mul,joinBlock_mul,joinBlock_power hx hy] at h
  exact h

end LieMemory
