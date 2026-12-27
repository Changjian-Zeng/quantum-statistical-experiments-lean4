import NcLiftLaws
import NcFloorProjection

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

theorem corner_choi {F : Sq (U ⊕ Q) →ₗ[ℂ] Sq (U ⊕ Q)}
    (hl : ∀ A, FloorP U Q * F A = F A) (hr : ∀ A, F A * FloorP U Q = F A) :
    FloorH U Q * choiOnPairs F = choiOnPairs F ∧
    choiOnPairs F * FloorH U Q = choiOnPairs F := by
  constructor
  · ext ⟨a,i⟩ ⟨b,j⟩
    simpa [choiOnPairs,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
      Matrix.one_apply,ite_mul] using congrArg (fun M => M i j) (hl (single a b 1))
  ext ⟨a,i⟩ ⟨b,j⟩
  simpa [choiOnPairs,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite] using congrArg (fun M => M i j) (hr (single a b 1))

omit [Fintype U] [Fintype Q] in
theorem choi_sub_id (F : Sq (U ⊕ Q) →ₗ[ℂ] Sq (U ⊕ Q)) (c : ℂ) :
    choiOnPairs (F - c • LinearMap.id) =
      choiOnPairs F - c • vecProj (FloorVec (1 : Sq (U ⊕ Q))) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [choiOnPairs,of_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,Matrix.sub_apply,Matrix.smul_apply,vecProj_apply,Matrix.one_apply,
    Matrix.single_apply]
  simp [eq_comm,ite_and]
  split_ifs <;> rfl

theorem lift_choi_support (Q : Type) [Fintype Q] [DecidableEq Q]
    (h : U) (C : Sq U →ₗ[ℂ] Sq U) :
    FloorK U Q * choiOnPairs (LiftMap Q h C) = choiOnPairs (LiftMap Q h C) ∧
    choiOnPairs (LiftMap Q h C) * FloorK U Q = choiOnPairs (LiftMap Q h C) := by
  let c := (C (MixU U)).trace
  let F := LiftMap Q h C - c • LinearMap.id
  have he (A) : F A = Inset Q (C (PullU h A)) - c • Inset Q (PullU h A) := by
    change LiftMap Q h C A - c • A = _
    rw [lift_apply,smul_sub]
    unfold c
    abel
  have hf := corner_choi (F := F)
    (by intro A; rw [he,Matrix.mul_sub,Matrix.mul_smul]; simp [fromBlocks_multiply])
    (by intro A; rw [he,Matrix.sub_mul,Matrix.smul_mul]; simp [fromBlocks_multiply])
  have hleft : FloorK U Q * choiOnPairs F = choiOnPairs F := by
    rw [← hf.1,← Matrix.mul_assoc,floor_kh]
  have hright : choiOnPairs F * FloorK U Q = choiOnPairs F := by
    rw [← hf.2,Matrix.mul_assoc,floor_hk]
  unfold F at hleft hright
  rw [choi_sub_id,Matrix.mul_sub,Matrix.mul_smul,floor_vec_left (floor_kv U Q)] at hleft
  rw [choi_sub_id,Matrix.sub_mul,Matrix.smul_mul,
    floor_vec_right (floor_k_adj U Q) (floor_kv U Q)] at hright
  exact ⟨sub_left_inj.mp hleft,sub_left_inj.mp hright⟩

end NoncommutingTargetRates
