import AcoFRoot
import AcoFGap

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem f_weighted_square {B V : Sq I} (hb : B.PosDef) (hv : V.PosDef) (U : Sq I) :
    0 ≤ (V * (U * B * Uᴴ)).trace ∧ ((V * (U * B * Uᴴ)).trace = 0 ↔ U = 0) := by
  obtain ⟨R,hr,he⟩ := f_square hv
  have h : (V * (U * B * Uᴴ)).trace = (R*U * B * (R*U)ᴴ).trace := by
    rw [conjTranspose_mul, hr.isHermitian.eq, ← he, Matrix.mul_assoc R R,
      ← Matrix.trace_mul_comm _ R]
    simp only [Matrix.mul_assoc]
  rw [h]
  have hp := hb.posSemidef.mul_mul_conjTranspose_same (R*U)
  refine ⟨hp.trace_nonneg,fun hh => ?_,fun hh => by simp [hh]⟩
  have hz := hp.trace_eq_zero_iff.mp hh
  apply hr.isUnit.mul_left_cancel
  rw [Matrix.mul_zero]
  ext i j
  exact congrFun (f_row_zero hb (U := R*U) (j := i) (by rw [hz]; rfl)) j

theorem f_variational {A B M T : Sq I} (hb : B.PosDef) (hm : M.PosDef)
    (he : M*B*M = A) (ht : T.PosDef) :
    2*(B*M).trace ≤ (B*T).trace + (A*T⁻¹).trace ∧
      ((B*T).trace + (A*T⁻¹).trace = 2*(B*M).trace ↔ T = M) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit
  have h := f_gap_term (1 : Sq I) M T T⁻¹ B hm.isHermitian.eq ht.isHermitian.eq
    (Matrix.nonsing_inv_mul T hd) (Matrix.mul_nonsing_inv T hd)
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,he] at h
  rw [Matrix.trace_mul_comm T,Matrix.trace_mul_comm M,Matrix.trace_mul_comm T⁻¹ A] at h
  have hh := f_weighted_square hb ht.inv (T-M)
  rw [h, show (B*T).trace - (B*M).trace - (B*M).trace + (A*T⁻¹).trace =
    (B*T).trace + (A*T⁻¹).trace - 2*(B*M).trace by ring,sub_nonneg,
    sub_eq_zero,sub_eq_zero] at hh
  exact hh

theorem f_solution_value {A B M : Sq I} (hm : M.PosDef) (he : M*B*M = A) :
    (B*M).trace + (A*M⁻¹).trace = 2*(B*M).trace := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit
  rw [← he,Matrix.mul_assoc _ M M⁻¹,Matrix.mul_nonsing_inv _ hd,Matrix.mul_one,
    Matrix.trace_mul_comm M,two_mul]

theorem f_unique {A B M T : Sq I} (hb : B.PosDef) (hm : M.PosDef)
    (he : M*B*M = A) (ht : T.PosDef) (hf : T*B*T = A) : T = M := by
  obtain ⟨hl,hi⟩ := f_variational hb hm he ht
  have hh := (f_variational hb ht hf hm).1
  rw [f_solution_value hm he] at hh
  exact hi.mp (le_antisymm ((f_solution_value ht hf).trans_le hh) hl)

theorem f_unique_root {A B : Sq I} (ha : A.PosDef) (hb : B.PosDef) :
    ∃! M : Sq I, M.PosDef ∧ M*B*M = A := by
  obtain ⟨M,hm,he⟩ := f_root ha hb
  exact ⟨M,⟨hm,he.symm⟩,fun _ h => f_unique hb hm he.symm h.1 h.2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem f_tensor_root {A B M : Sq I} {C D N : Sq J}
    (hm : M.PosDef) (he : M*B*M = A) (hn : N.PosDef) (hf : N*D*N = C) :
    (M ⊗ₖ N).PosDef ∧ (M ⊗ₖ N) * (B ⊗ₖ D) * (M ⊗ₖ N) = A ⊗ₖ C ∧
      ((B ⊗ₖ D) * (M ⊗ₖ N)).trace = (B*M).trace * (D*N).trace := by
  refine ⟨hm.kronecker hn,?_,?_⟩
  · rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,he,hf]
  · rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]

theorem f_tensor_value {A B M : Sq I} {C D N : Sq J} {W : Sq (I × J)}
    (hb : B.PosDef) (hd : D.PosDef) (hm : M.PosDef) (he : M*B*M = A)
    (hn : N.PosDef) (hf : N*D*N = C) (hw : W.PosDef)
    (hg : W * (B ⊗ₖ D) * W = A ⊗ₖ C) :
    W = M ⊗ₖ N ∧ ((B ⊗ₖ D) * W).trace = (B*M).trace * (D*N).trace := by
  obtain ⟨hp,hq,hs⟩ := f_tensor_root hm he hn hf
  have H := f_unique (hb.kronecker hd) hp hq hw hg
  exact ⟨H,by rw [H]; exact hs⟩

end ArithmeticCriticalObstruction
