import NcManySupportPair

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m : ℕ} {U Q D I O : Type}

theorem many_vec_sum [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (Φ : CPMap I O) :
    choiOnPairs Φ.toLinearMap = ∑ r, vecProj (Φ.kraus r).vec := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change Φ.apply (Matrix.single a b 1) x y = _
  rw [CPMap.apply,Matrix.sum_apply,Matrix.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [vecProj_apply]
  change _ = Φ.kraus r x a * star (Φ.kraus r y b)
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem many_vec_sandwich [Fintype D] (A : Sq D) (x : D → ℂ) :
    A * vecProj x * Aᴴ = vecProj (A *ᵥ x) := by
  rw [vecProj,mul_vecMulVec,vecMulVec_mul,← star_mulVec,vecProj]

theorem many_vec_zero [Fintype I] (v : I → D → ℂ)
    (h : ∑ i, vecProj (v i) = 0) (i : I) : v i = 0 := by
  funext x
  have hh := congrArg (fun A : Sq D => (A x x).re) h
  simp only [Matrix.sum_apply,Complex.re_sum,vecProj_apply,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Matrix.zero_apply,Complex.zero_re] at hh
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp hh i (mem_univ i))

theorem many_kraus_vec [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (Φ : CPMap I O) {K : Sq (I × O)}
    (hk : K * choiOnPairs Φ.toLinearMap = choiOnPairs Φ.toLinearMap)
    (r : Fin Φ.krausLen) : K *ᵥ (Φ.kraus r).vec = (Φ.kraus r).vec := by
  have hh : (1 - K) * choiOnPairs Φ.toLinearMap * (1 - K)ᴴ = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,hk,sub_self,Matrix.zero_mul]
  rw [many_vec_sum,Matrix.mul_sum,Matrix.sum_mul] at hh
  simp only [many_vec_sandwich] at hh
  have hx := many_vec_zero (fun i => (1 - K) *ᵥ (Φ.kraus i).vec) hh r
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hx
  exact (sub_eq_zero.mp hx).symm

theorem many_vec_consequence [Fintype I] [Fintype O] [DecidableEq O]
    {A : Matrix O I ℂ} {V : Sq I} {W : Sq O} {K : Sq (I × O)}
    (h : K *ᵥ A.vec = A.vec) (he : (Vᵀ ⊗ₖ W) * K = (Vᵀ ⊗ₖ (1 : Sq O)) * K) :
    W * A * V = A * V := by
  have hh := congrArg (fun B => B *ᵥ A.vec) he
  simp only [← Matrix.mulVec_mulVec,h,kronecker_mulVec_vec,transpose_transpose,
    Matrix.one_mul] at hh
  ext x y
  exact congrFun hh (y,x)

end NoncommutingTargetRates
