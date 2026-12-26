import QuantumCommon.OrderScaleCycle
import QuantumCommon.SupportGap

/-! Common nonzero range is equivalent to admitting a common right
factorization with nonzero trace. This criterion uses no positivity.
A whole direct sum inherits the property from one slot. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000

variable {I : Type} [Fintype I] {A B : Sq I}

def SharedRange (A B : Sq I) : Prop :=
  ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range A.mulVecLin ∧ v ∈ LinearMap.range B.mulVecLin

theorem shared_factor_iff :
    SharedRange A B ↔ ∃ U V : Sq I, A*U = B*V ∧ (A*U).trace ≠ 0 := by
  classical
  constructor
  · rintro ⟨v,hv,⟨p,hp⟩,⟨q,hq⟩⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    let col (u : I → ℂ) := Matrix.of fun i l : I => if l = j then u i else 0
    have e (M : Sq I) (w : I → ℂ) : M * col w = col (M *ᵥ w) := by
      ext i l
      by_cases h : l = j
      · simp [col,h,Matrix.mul_apply,mulVec,dotProduct]
      · simp [col,h,Matrix.mul_apply]
    change A *ᵥ p = v at hp
    change B *ᵥ q = v at hq
    refine ⟨col p,col q,by rw [e,e,hp,hq],?_⟩
    rw [e,hp]
    change v j ≠ 0 at hj
    simpa [col,trace,diag] using hj
  · rintro ⟨U,V,he,ht⟩
    have h : ∃ j, (A*U)ᵀ j ≠ 0 := by
      by_contra! hz
      have h0 : A*U = 0 := by
        ext i j
        exact congrFun (hz j) i
      exact ht (by rw [h0,trace_zero])
    obtain ⟨j,hj⟩ := h
    exact ⟨_,hj,⟨Uᵀ j,rfl⟩,⟨Vᵀ j,by rw [he]; rfl⟩⟩

open ZeroInterDuality

private theorem direct_block_action {N : ℕ} (D : Fin N → ℕ)
    (M : ∀ j : Fin N, Sq (Fin (D j))) (j : Fin N) :
    directSumMat D M * blockIso D j = blockIso D j * M j := by
  unfold directSumMat
  rw [Matrix.sum_mul,Finset.sum_eq_single (f := fun i =>
    blockIso D i * M i * (blockIso D i)ᴴ * blockIso D j) j]
  · rw [Matrix.mul_assoc,blockIso_conjTranspose_mul_self,Matrix.mul_one]
  · intro i _ hij
    rw [Matrix.mul_assoc,blockIso_conjTranspose_mul_ne D hij,Matrix.mul_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem shared_direct_slot {N : ℕ} (D : Fin N → ℕ)
    (M P : ∀ j : Fin N, Sq (Fin (D j))) (j : Fin N)
    (h : SharedRange (M j) (P j)) (r : ℂ) (hr : r ≠ 0) :
    SharedRange (r • directSumMat D M) (r • directSumMat D P) := by
  obtain ⟨U,V,he,ht⟩ := shared_factor_iff.mp h
  let lift (Z : Sq (Fin (D j))) := blockIso D j * Z * (blockIso D j)ᴴ
  have e (Q : ∀ i : Fin N, Sq (Fin (D i))) (Z : Sq (Fin (D j))) :
      (r • directSumMat D Q) * lift Z = r • lift (Q j * Z) := by
    unfold lift
    rw [Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,direct_block_action,
      Matrix.mul_assoc (blockIso _ _) (Q j) Z]
  apply shared_factor_iff.mpr
  refine ⟨lift U,lift V,by rw [e,e,he],?_⟩
  rw [e,trace_smul,smul_eq_mul]
  apply mul_ne_zero hr
  unfold lift
  rwa [Matrix.trace_mul_cycle,blockIso_conjTranspose_mul_self,Matrix.one_mul]

end QuantumCommon
