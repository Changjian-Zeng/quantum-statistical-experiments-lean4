import CtTrimBranch

namespace CentralTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I J B G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype G]

theorem trim_gather (P : G → CPMap I J) :
    ∃ Q : CPMap I J, Q.krausSum = ∑ g, (P g).krausSum ∧
      ∀ X, Q.apply X = ∑ g, (P g).apply X := by
  let e := Fintype.equivFin (Σ g, Fin (P g).krausLen)
  let K := fun t : Σ g, Fin (P g).krausLen => (P t.1).kraus t.2
  refine ⟨⟨_,fun r => K (e.symm r)⟩,?_,?_⟩
  · unfold CPMap.krausSum
    dsimp only
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,K]
  intro X
  unfold CPMap.apply
  dsimp only
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sigma,K]

theorem trim_collect (M : CPMap I J) (P : G → CPMap I J) :
    ∃ Q : CPMap I J, Q.krausSum = M.krausSum + ∑ g, (P g).krausSum ∧
      ∀ X, Q.apply X = M.apply X + ∑ g, (P g).apply X := by
  obtain ⟨Q,hQ,h⟩ := trim_gather (Sum.elim (fun _ : Unit => M) P)
  exact ⟨Q,by simpa [Fintype.sum_sum_type] using hQ,fun X => by
    simpa [Fintype.sum_sum_type] using h X⟩

theorem trim_scale (P : CPMap I J) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Q : CPMap I J, Q.krausSum = (r:ℂ) • P.krausSum ∧ ∀ X, Q.apply X = (r:ℂ) • P.apply X := by
  have h : (↑(√r):ℂ) * (↑(√r):ℂ) = r := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt hr]
  refine ⟨⟨P.krausLen,fun i => (↑(√r):ℂ) • P.kraus i⟩,?_,?_⟩
  · simp only [CPMap.krausSum,conjTranspose_smul,RCLike.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,Finset.smul_sum]
  intro X
  simp only [CPMap.apply,conjTranspose_smul,RCLike.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,Finset.smul_sum]

theorem trim_extend (P : CPMap I J) (B : Type) [Fintype B] [DecidableEq B] :
    ∃ Q : CPMap (B × I) J, Q.krausSum = (1 : Sq B) ⊗ₖ P.krausSum ∧
      ∀ Z X, Q.apply (Z ⊗ₖ X) = (Matrix.trace Z) • P.apply X := by
  let K (r : Fin P.krausLen) (b : B) :=
    Matrix.of (fun (j : J) (a : B × I) => if b = a.1 then P.kraus r j a.2 else 0)
  let e := Fintype.equivFin (B × Fin P.krausLen)
  let S := fun i => K (e.symm i).2 (e.symm i).1
  refine ⟨⟨_,S⟩,?_,?_⟩
  · change ∑ i, (S i)ᴴ * S i = _
    rw [← e.sum_comp]
    simp only [S,Equiv.symm_apply_apply,Fintype.sum_prod_type]
    ext ⟨b,i⟩ ⟨c,j⟩
    simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,K,
      kronecker_apply,Matrix.one_apply,CPMap.krausSum,ite_mul,zero_mul,
      mul_ite,mul_zero]
    by_cases h : b = c
    · subst c
      simp
    · simp [h,Ne.symm h]
  intro Z X
  change ∑ i, S i * (Z ⊗ₖ X) * (S i)ᴴ = _
  rw [← e.sum_comp]
  simp only [S,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  rw [Matrix.trace,sum_smul]
  refine sum_congr rfl fun b _ => ?_
  rw [CPMap.apply,Finset.smul_sum]
  refine sum_congr rfl fun r _ => ?_
  ext i j
  simp only [K,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.diag,ite_mul,mul_ite,
    Matrix.of_apply,conjTranspose_apply,apply_ite star,star_zero,mul_zero,zero_mul,kronecker_apply]
  simp [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_left_comm]

theorem trim_complete (P : CPMap I J) (U : CPTPMap B J) (R : Sq I)
    (hr : 0 ≤ R) (hfull : P.krausSum + R = 1) :
    ∃ Φ : CPTPMap (B × I) J, ∀ Z X,
      Φ.apply (Z ⊗ₖ X) = Z.trace • P.apply X + (R*X).trace • U.apply Z := by
  obtain ⟨M,hM,hm⟩ := trim_extend P B
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr
  rw [Matrix.star_eq_conjTranspose] at hS
  have he : M.krausSum + (weightedBranch U S).krausSum = 1 := by
    rw [hM,weightedBranch_sum,← hS,← Matrix.kronecker_add,hfull,Matrix.one_kronecker_one]
  obtain ⟨Φ,hΦ⟩ := merge_cp_branches _ _ he
  refine ⟨Φ,fun Z X => ?_⟩
  rw [hΦ,hm,weightedBranch_apply,← hS]

end CentralTargetRates
