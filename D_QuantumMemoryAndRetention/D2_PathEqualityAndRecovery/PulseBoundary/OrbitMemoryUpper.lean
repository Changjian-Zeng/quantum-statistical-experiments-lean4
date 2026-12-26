import OrbitTensorExponential
import ResolvingChannel

noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d h m n : ℕ} {X : Fin h → Space d}

theorem commute_middle {U Y M : TensorMat d m} (unit : IsUnit U)
    (outer : Commute M U) (all : Commute M (U * Y * U)) : Commute M Y := by
  change M * Y = Y * M
  apply unit.mul_left_cancel
  apply unit.mul_right_cancel
  calc
    U * (M * Y) * U = M * (U * Y * U) := by
      rw [← Matrix.mul_assoc,← outer.eq]
      simp only [Matrix.mul_assoc]
    _ = U * Y * U * M := all.eq
    _ = U * (Y * M) * U := by
      rw [Matrix.mul_assoc (U*Y),← outer.eq,← Matrix.mul_assoc,Matrix.mul_assoc U Y M]

def collective (X : Fin h → Space d) (a : Fin h) (m : ℕ)
    (j : complexForm (hull (generators X a))) := tensorMatrix m j.val

theorem copies_commute (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (M : TensorMat d m) (hm : ∀ j, Commute M (collective X a m j)) (i : Fin h) :
    Commute M (copies X m i) := by
  let G := hull (generators X a)
  let U := cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) (X a)
  let Y := U * X i * U
  have hU : IsStrictlyPositive U := by
    rw [show U = CFC.rpow (X a) (-(1:ℝ)/2) from
      (CFC.rpow_eq_cfc_real (hf a).1.isStrictlyPositive.nonneg).symm]
    exact IsStrictlyPositive.rpow _ _ (hf a).1.isStrictlyPositive
  have hY : IsStrictlyPositive Y := by
    have e := (hf i).1.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU.isUnit)
    rw [show Uᴴ = U from hU.isSelfAdjoint] at e
    exact e.isStrictlyPositive
  have aG : CFC.log (X a) ∈ G := hull_includes (generators X a) (Set.mem_insert _ _)
  have yG : CFC.log Y ∈ G := hull_includes (generators X a) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have Ucomm : Commute M (tensorPowerMat U m) := by
    have e : Commute M (tensorMatrix m ((-(1:ℝ)/2) • CFC.log (X a))) :=
      hm ⟨_,real_part_mem (G.smul_mem _ aG)⟩
    have eq := e.exp_right
    rw [tensor_exp,scaled_log_exp (hf a).1.isStrictlyPositive] at eq
    exact eq
  have Ycomm : Commute M (tensorPowerMat U m * copies X m i * tensorPowerMat U m) := by
    have e : Commute M (tensorMatrix m (CFC.log Y)) := hm ⟨_,real_part_mem yG⟩
    have eq := e.exp_right
    rw [tensor_exp,CFC.exp_log _ hY] at eq
    rw [copies,tensorPowerMat_mul,tensorPowerMat_mul]
    exact eq
  exact commute_middle (tensorPowerMat_posDef (Matrix.isStrictlyPositive_iff_posDef.mp hU) m).isUnit
    Ucomm Ycomm

theorem memory_upper (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    ∃ t : ℕ, 0 < t ∧ ∀ (aux : Bool) (n m : ℕ), m ≤ n →
      cost aux X n m ≤ t^exponent X a * (m+1)^exponent X a := by
  obtain ⟨t,ht,bd⟩ := tensor_block_dimension X a
  refine ⟨t,ht,?_⟩
  intro aux n m le
  apply upper_from_dimension aux hf le ht (A := collective X a m)
  · exact tensor_adjoint_closed (generated_hermitian X a) m
  · exact copies_commute hf a
  · intro P q
    exact bd m P q.1 q.2.1 (simple_restrict q)

end LieMemory
