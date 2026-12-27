import SbPair
import QuantumCommon.IndexOrderTensor

namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker

private def firstTwo (n : ℕ) :
    (Fin (n+2) → Fin 2) ≃ ((Fin 2 × Fin 2) × (Fin n → Fin 2)) :=
  ((stepWord _ (n+1)).trans (Equiv.prodCongr (Equiv.refl _) (stepWord _ n))).trans
    (Equiv.prodAssoc _ _ _).symm

private theorem firstTwo_power (A : Sq (Fin 2)) (n : ℕ) :
    tensorPowerMat A (n+2) =
      ((A ⊗ₖ A) ⊗ₖ tensorPowerMat A n).submatrix (firstTwo n) (firstTwo n) := by
  rw [step_tensor A (n+1), step_tensor A n]
  ext x y : 1
  simp only [submatrix_apply, kroneckerMap_apply, mul_assoc]
  rfl

/-- The first two letters are antisymmetric. The remaining letters are zero. -/
def altWord (n : ℕ) : Sq (Fin (n+2) → Fin 2) :=
  (altPair ⊗ₖ tensorPowerMat center n).submatrix (firstTwo n) (firstTwo n)

theorem altWord_state (h : IsQuantumState center) (n : ℕ) : IsQuantumState (altWord n) := by
  have hV := tensorPowerMat_isQuantumState h n
  refine ⟨(altPair_state.1.kronecker hV.1).submatrix (firstTwo n), ?_⟩
  refine ((firstTwo n).sum_comp (fun i => (altPair ⊗ₖ tensorPowerMat center n) i i)).trans ?_
  change (altPair ⊗ₖ tensorPowerMat center n).trace = 1
  rw [trace_kronecker, altPair_state.2, hV.2, one_mul]

private theorem scalar_power (c : ℝ) (A : Sq (Fin 2)) (n : ℕ) :
    tensorPowerMat (c • A) n = c^n • tensorPowerMat A n := by
  ext x y : 1
  simp only [tensorPowerMat_apply, Matrix.smul_apply, Complex.real_smul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_pow]

private theorem pair_tail {I J : Type} (V D A : Sq I) (P B : Sq J) (a b c : ℝ)
    (h : (a • V + b • D).PosSemidef) (g : (c • P).PosSemidef)
    (hAB : a • V + b • D ≤ A) (hPB : c • P ≤ B) :
    (c*a) • (V ⊗ₖ P) + (c*b) • (D ⊗ₖ P) ≤ A ⊗ₖ B := by
  have f : (a • V + b • D) ⊗ₖ (c • P) ≤ A ⊗ₖ B :=
    indexOrder_kron_mono h g hAB hPB
  rwa [kronecker_smul, add_kronecker, smul_kronecker, smul_kronecker,
    smul_add, smul_smul, smul_smul] at f

private theorem permuted_pair {I J : Type} (e : J ≃ I) (V D A : Sq I) (a b : ℝ)
    (h : a • V + b • D ≤ A) :
    a • V.submatrix e e + b • D.submatrix e e ≤ A.submatrix e e :=
  (Matrix.le_iff.mp h).submatrix e

theorem word_lower (h : IsQuantumState center) (s : Bool) (hs : IsQuantumState (side s))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    (1-u)^(n+2) • tensorPowerMat center (n+2) + (u*(1-u)^(n+1)/2) • altWord n ≤
      tensorPowerMat (mix s u) (n+2) := by
  have h0 : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have hA := ((h.1.kronecker h.1).smul (sq_nonneg (1-u))).add
    (altPair_state.1.smul (div_nonneg (mul_nonneg hu h0) (by norm_num : (0:ℝ) ≤ 2)))
  have hB := (tensorPowerMat_posSemidef h.1 n).smul (pow_nonneg h0 n)
  have hP : (1-u) • center ≤ mix s u := by
    rw [mix_eq]
    exact le_add_of_nonneg_right (hs.1.smul hu).nonneg
  have hT : tensorPowerMat ((1-u) • center) n ≤ tensorPowerMat (mix s u) n :=
    indexOrder_tensor_mono (h.1.smul h0) hP n
  rw [scalar_power] at hT
  have f := pair_tail _ _ _ _ _ _ _ _ hA hB (pair_lower s hu hu' hs.1) hT
  rw [← pow_add, show (1-u)^n * (u*(1-u)/2) = u*(1-u)^(n+1)/2 by rw [pow_succ]; ring] at f
  rw [firstTwo_power, firstTwo_power]
  exact permuted_pair (firstTwo n) _ _ _ _ _ f

end CatSep
