import CtTrimGroups

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B G T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype G]

theorem trim_weight {R ρ : Sq I} (hr : 0 ≤ R) {ξ : ℝ} (hu : R ≤ ((2*ξ:ℝ):ℂ) • (1:Sq I))
    (hρ : IsQuantumState ρ) : 0 ≤ (R * ρ).trace ∧ (R * ρ).trace.re ≤ 2*ξ := by
  refine ⟨(positive_trace_product (Matrix.nonneg_iff_posSemidef.mp hr) hρ.1).1,?_⟩
  rw [Matrix.trace_mul_comm]
  apply (reserve_trace _ _ _ hρ.1 hu).trans
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,hρ.2,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem trim_swap (P : CPMap (I × B) J) (F : Sq I) (G : Sq B)
    (h : P.krausSum = F ⊗ₖ G) :
    ∃ Q : CPMap (B × I) J, Q.krausSum = G ⊗ₖ F ∧
      ∀ Z X, Q.apply (Z ⊗ₖ X) = P.apply (X ⊗ₖ Z) := by
  let e := Equiv.prodComm B I
  let r := Equiv.refl J
  refine ⟨⟨P.krausLen, fun i => (P.kraus i).submatrix r e⟩,?_,?_⟩
  · have he : G ⊗ₖ F = P.krausSum.submatrix e e := by
      rw [h]
      ext x y
      simp [e,kroneckerMap_apply,mul_comm]
    rw [he]
    simp only [CPMap.krausSum,conjTranspose_submatrix,submatrix_mul_equiv]
    ext x y
    simp [Matrix.sum_apply]
  intro Z X
  have he : Z ⊗ₖ X = (X ⊗ₖ Z).submatrix e e := by
    ext x y
    simp [e,kroneckerMap_apply,mul_comm]
  rw [he]
  simp only [CPMap.apply,conjTranspose_submatrix,submatrix_mul_equiv]
  rfl

theorem trim_aux (P : CPMap B J) (R : Sq I) (hr : 0 ≤ R) :
    ∃ Q : CPMap (B × I) J, Q.krausSum = P.krausSum ⊗ₖ R ∧
      ∀ Z X, Q.apply (Z ⊗ₖ X) = (R*X).trace • P.apply Z := by
  obtain ⟨L,hL,hl⟩ := trim_extend P I
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr
  rw [Matrix.star_eq_conjTranspose] at hS
  obtain ⟨M,hM,hm,_⟩ := trim_precompose L (S ⊗ₖ (1:Sq B))
  have he : M.krausSum = R ⊗ₖ P.krausSum := by
    rw [hM,hL,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,hS]
  obtain ⟨Q,hQ,hq⟩ := trim_swap M _ _ he
  refine ⟨Q,hQ,?_⟩
  intro Z X
  rw [hq,hm,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hl,trace_mul_cycle,hS]

theorem trim_side (P : CPMap I J) (V : CPMap B J) {ξ : ℝ} (hu : ξ ≤ 1)
    (R : Sq I) (hr : 0 ≤ R) :
    ∃ Q : CPMap (B × I) J,
      Q.krausSum = (1:Sq B) ⊗ₖ (((1-ξ:ℝ):ℂ) • P.krausSum) + V.krausSum ⊗ₖ R ∧
      ∀ Z X, (Z : Sq B).trace = 1 →
        Q.apply (Z ⊗ₖ X) = ((1-ξ:ℝ):ℂ) • P.apply X + (R*X).trace • V.apply Z := by
  obtain ⟨M,hM,hm⟩ := trim_scale P (sub_nonneg.mpr hu)
  obtain ⟨L,hL,hl⟩ := trim_extend M B
  obtain ⟨A,hA,ha⟩ := trim_aux V R hr
  obtain ⟨Q,hQ,hq⟩ := trim_collect L (fun _ : Unit => A)
  refine ⟨Q,?_,?_⟩
  · rw [hQ,Fintype.sum_unique,hL,hM,hA]
  intro Z X hz
  rw [hq,Fintype.sum_unique,hl,hz,one_smul,hm,ha]

end CentralTargetRates
