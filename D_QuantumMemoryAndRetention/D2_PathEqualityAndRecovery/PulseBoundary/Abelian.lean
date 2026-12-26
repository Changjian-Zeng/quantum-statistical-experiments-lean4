import Commuting
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {h d : ℕ} {X : Fin h → Space d}

theorem remove_outer {U Y Z : Space d} (unit : IsUnit U) (a : Commute U Z)
    (b : Commute (U * Y * U) Z) : Commute Y Z := by
  change Y * Z = Z * Y
  apply unit.mul_left_cancel
  apply unit.mul_right_cancel
  calc
    U * (Y * Z) * U = U * Y * U * Z := by
      rw [← Matrix.mul_assoc U,Matrix.mul_assoc (U*Y),← a.eq,← Matrix.mul_assoc]
    _ = Z * (U * Y * U) := b.eq
    _ = U * (Z * Y) * U := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← a.eq,Matrix.mul_assoc U Z Y]

theorem exponent_zero_iff (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    exponent X a = 0 ↔ ∀ i j, Commute (X i) (X j) := by
  refine ⟨fun he => ?_, fun e => commuting_exponent e a⟩
  have hp := exact_exponent X a
  rw [he, mul_zero] at hp
  let G := hull (generators X a)
  have ab : ∀ P ∈ G, ∀ Q ∈ G, Commute P Q := (peak_zero_iff _).mp hp
  let U := cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) (X a)
  let Y (i : Fin h) := U * X i * U
  have hU : IsStrictlyPositive U := by
    rw [show U = CFC.rpow (X a) (-(1:ℝ)/2) from
      (CFC.rpow_eq_cfc_real (hf a).1.isStrictlyPositive.nonneg).symm]
    exact IsStrictlyPositive.rpow _ _ (hf a).1.isStrictlyPositive
  have hY (i : Fin h) : IsStrictlyPositive (Y i) := by
    have e := (hf i).1.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU.isUnit)
    rw [show Uᴴ = U from hU.isSelfAdjoint] at e
    exact e.isStrictlyPositive
  have hA : CFC.log (X a) ∈ G := hull_includes (generators X a) (Set.mem_insert _ _)
  have hB (i : Fin h) : CFC.log (Y i) ∈ G :=
    hull_includes (generators X a) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have right (i j) : Commute (Y i) (Y j) := by
    have e := (ab _ (hB i) _ (hB j)).exp_left.exp_right
    rwa [CFC.exp_log _ (hY i),CFC.exp_log _ (hY j)] at e
  have left (i) : Commute U (Y i) := by
    have e := (ab _ hA _ (hB i)).exp_left.exp_right
    rw [CFC.exp_log _ (hf a).1.isStrictlyPositive,CFC.exp_log _ (hY i)] at e
    exact e.cfc_real _
  have mid (i j) : Commute (X i) (Y j) := remove_outer hU.isUnit (left j) (right i j)
  have ux (i) : Commute U (X i) :=
    (remove_outer hU.isUnit (Commute.refl U) (left i).symm).symm
  exact fun i j => remove_outer hU.isUnit (ux j) (mid j i).symm

theorem exponent_independent_zero (hf : ∀ i, IsFaithfulState (X i)) (a b : Fin h) :
    exponent X a = 0 ↔ exponent X b = 0 :=
  (exponent_zero_iff hf a).trans (exponent_zero_iff hf b).symm

end LieMemory
