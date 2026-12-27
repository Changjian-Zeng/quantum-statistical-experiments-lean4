import NxRotBase
import NxSelectPack

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

scoped notation "RotSlice" => (fun {I J : Type} (M : Matrix (I × J) (I × Unit) ℂ) (j : J) =>
  Matrix.submatrix M (fun i => (i,j)) (fun t => (t,())))

omit [DecidableEq I] [DecidableEq J] in
theorem rot_gram (M : Matrix (I × J) (I × Unit) ℂ) :
    ∑ j, (RotSlice M j)ᴴ * RotSlice M j =
      (Mᴴ*M).submatrix (fun t => (t,())) (fun t => (t,())) := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,submatrix_apply,Fintype.sum_prod_type,
    conjTranspose_apply]
  exact sum_comm

theorem rot_trace (F : CPTPMap (I × Unit) (I × J)) :
    ∃ G : CPTPMap I I, ∀ k, ∃ t j, G.kraus k = RotSlice (F.kraus t) j := by
  obtain ⟨G,hg,hk⟩ := select_stack (fun _ : J => F.krausLen)
    (fun j t => RotSlice (F.kraus t) j)
  have ht : G.krausSum = 1 := by
    rw [hg,sum_comm]
    simp only [rot_gram]
    have hz : (∑ t, (F.kraus t)ᴴ * F.kraus t) = 1 := F.trace_preserving
    rw [← submatrix_one (fun t : I => (t,())) (by exact fun _ _ h => congrArg Prod.fst h),← hz]
    ext a b
    simp only [Matrix.sum_apply,submatrix_apply]
  refine ⟨⟨G,ht⟩,fun k => ?_⟩
  obtain ⟨j,t,h⟩ := hk k
  exact ⟨t,j,h⟩

omit [DecidableEq I] in
theorem rot_slice_mul (M : Matrix (I × J) (I × Unit) ℂ) (j : J) (A B : Sq I) :
    RotSlice ((A ⊗ₖ (1:Sq J))*M*(B ⊗ₖ (1:Sq Unit))) j =
      A*RotSlice M j*B := by
  ext x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rot_slice_right (M : Matrix (I × J) (I × Unit) ℂ) (j : J) (B : Sq I) :
    RotSlice (M*(B ⊗ₖ (1:Sq Unit))) j = RotSlice M j*B := by
  ext x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type]

theorem RotAt.plain {u : U} {W : T → Sq (U ⊕ Q)} (h : RotAt u W m l g) :
    PlainAt W m l g := by
  obtain ⟨F,hf,hk,_⟩ := h
  obtain ⟨G,hG⟩ := rot_trace F
  refine ⟨G,?_,?_⟩
  · intro k
    obtain ⟨t,j,hj⟩ := hG k
    rw [hj,degree_space]
    exact hf t j ()
  intro i k
  obtain ⟨t,j,hj⟩ := hG k
  rw [hj,← rot_slice_mul,hk,rot_slice_right]

end NoncommutingTargetRates
