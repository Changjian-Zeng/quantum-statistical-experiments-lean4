import NcManySupportVec

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m : ℕ} {U Q D I O : Type}

theorem many_slot_contain [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    {V : Sq (U ⊕ Q)} (hv : V*V = V) (hu : V * FloorP U Q = FloorP U Q) :
    (Vᵀ ⊗ₖ V) * FloorK U Q = (Vᵀ ⊗ₖ (1:Sq (U ⊕ Q))) * FloorK U Q := by
  apply Matrix.mulVec_injective
  funext x
  let A : Sq (U ⊕ Q) := Matrix.of fun y z => (FloorK U Q *ᵥ x) (z,y)
  have he : FloorK U Q *ᵥ x = A.vec := rfl
  have he' : FloorK U Q *ᵥ x = FloorVec A := rfl
  have ha : FloorK U Q *ᵥ FloorVec A = FloorVec A := by
    rw [← he',Matrix.mulVec_mulVec,floor_k_idem]
  obtain ⟨c,N,hN,hn⟩ := (floor_k_iff U Q A).mp ha
  have hV : V * N = N := by rw [← hn,← Matrix.mul_assoc,hu]
  have hh : V * A * V = A * V := by
    rw [hN,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,hV,Matrix.add_mul,Matrix.smul_mul,
      hv,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,kronecker_mulVec_vec,
    kronecker_mulVec_vec,transpose_transpose,Matrix.one_mul,hh]

scoped notation "ManySpace" => (fun (m : ℕ) (I : Type) [DecidableEq I] {D : Type}
    (V : Sq D) => tensorPowerMat V m ⊗ₖ (1 : Sq I))

variable [DecidableEq I] [DecidableEq O]

theorem many_space_shuffle (A B : Sq D) (m : ℕ) (I O : Type)
    [DecidableEq I] [DecidableEq O] :
    ((ManySpace m I A)ᵀ ⊗ₖ ManySpace m O B).submatrix (manyPair m D I O)
      (manyPair m D I O) = ManySpace m (I × O) (Aᵀ ⊗ₖ B) := by
  ext x y
  simp only [submatrix_apply,kroneckerMap_apply,Matrix.transpose_apply,tensorPowerMat_apply,
    manyPair,Equiv.coe_fn_mk,prod_mul_distrib,Matrix.one_apply,Prod.ext_iff]
  by_cases hx : x.2.1 = y.2.1 <;> by_cases hy : x.2.2 = y.2.2 <;>
    simp [hx,hy,eq_comm]

theorem many_space_one [DecidableEq D] (m : ℕ) (I : Type) [DecidableEq I] :
    ManySpace m I (1:Sq D) = 1 := by
  dsimp only
  rw [tensorPowerMat_one,one_kronecker_one]

theorem many_space_mul [Fintype D] [Fintype I] (A B : Sq D) :
    ManySpace m I A * ManySpace m I B = ManySpace m I (A*B) := by
  rw [← mul_kronecker_mul,tensorPowerMat_mul,Matrix.one_mul]

variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] [Fintype I] [Fintype O]

theorem many_space_support {V : Sq (U ⊕ Q)} (hv : V*V = V)
    (hu : V * FloorP U Q = FloorP U Q) :
    ((ManySpace m I V)ᵀ ⊗ₖ ManySpace m O V) * ManySupport m U Q I O =
      ((ManySpace m I V)ᵀ ⊗ₖ (1 : Sq (Space m (U ⊕ Q) O))) * ManySupport m U Q I O := by
  let e := manyPair m (U ⊕ Q) I O
  have he : (1 : Sq (Space m (U ⊕ Q) O)) = ManySpace m O (1 : Sq (U ⊕ Q)) :=
    (many_space_one _ _).symm
  apply submatrix_injective e.surjective e.surjective
  refine (submatrix_mul _ _ e e e e.bijective).trans (Eq.trans ?_
    (submatrix_mul _ _ e e e e.bijective).symm)
  rw [he]
  unfold e
  rw [many_space_shuffle,many_space_shuffle,many_support_pair,many_space_mul,
    many_space_mul,many_slot_contain hv hu]

end NoncommutingTargetRates
