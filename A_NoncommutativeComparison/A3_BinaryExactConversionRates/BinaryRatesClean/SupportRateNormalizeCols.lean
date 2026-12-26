import ArcResult

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {I D F J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] {X : Sq I} {K : Sq D}

theorem normalize_col_le {A : Matrix (I × D) F ℂ} (e : A * Aᴴ ≤ X ⊗ₖ K) :
    ((1 : Sq I) ⊗ₖ binFlagProj K) * A = A := by
  let P := (1 : Sq I) ⊗ₖ binFlagProj K
  let Q := 1 - P
  have z : Q * (X ⊗ₖ K) = 0 := by
    unfold Q P
    rw [Matrix.sub_mul, Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul,
      binFlagProj_fix, sub_self]
  have le := (Matrix.le_iff.mp e).mul_mul_conjTranspose_same Q
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, z, Matrix.zero_mul] at le
  have b : Q * A = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    have t : Q * A * (Q * A)ᴴ = 0 := by
      apply le_antisymm _ (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using le
    rw [t, trace_zero]
  unfold Q at b
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at b
  exact b.symm

theorem normalize_col {A : Matrix (I × D) F ℂ} (e : A * Aᴴ = X ⊗ₖ K) :
    ((1 : Sq I) ⊗ₖ binFlagProj K) * A = A :=
  normalize_col_le e.le

theorem normalize_cols [Fintype J] {A : J → Matrix (I × D) F ℂ}
    (e : ∑ j, A j * (A j)ᴴ = X ⊗ₖ K) (j : J) :
    ((1 : Sq I) ⊗ₖ binFlagProj K) * A j = A j := by
  apply normalize_col_le (X := X)
  rw [← e]
  exact Finset.single_le_sum (fun i _ =>
    (Matrix.posSemidef_self_mul_conjTranspose (A i)).nonneg) (Finset.mem_univ j)

end ArcRates
#print axioms ArcRates.normalize_col_le
#print axioms ArcRates.normalize_col
#print axioms ArcRates.normalize_cols
