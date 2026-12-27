import NcManyRestrictStar

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

omit [Fintype D] [Fintype I] [Fintype O] [DecidableEq O] in
theorem flip_star_unit (T : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O))
    (h : FlipSuper (SuperMat m D I O T) = SuperMat m D I O T) (x y : Space m D I) :
    (T (single x y 1))ᴴ = T (single y x 1) := by
  ext a b
  exact congrArg (fun B : Super m D I O =>
    B ((opPair m D O).symm (a,b)) ((opPair m D I).symm (y,x))) h

omit [Fintype O] [DecidableEq O] in
theorem flip_star_action (T : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O))
    (h : FlipSuper (SuperMat m D I O T) = SuperMat m D I O T)
    (A : Sq (Space m D I)) : T Aᴴ = (T A)ᴴ := by
  rw [← unit_expansion A]
  simp only [map_sum,map_smul,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_single,star_one,flip_star_unit T h]

theorem many_star (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O)) (ht : ∀ A, T Aᴴ = (T A)ᴴ)
    (A : Sq (Space m (U ⊕ Q) I)) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) Aᴴ =
      (ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) A)ᴴ := by
  apply flip_star_action
  rw [action_grid,← extend_flip_super,star_flip_super T ht]

omit [DecidableEq D] [Fintype D] [DecidableEq O] [Fintype O] in
theorem linear_star_of_hermitian (T : Sq D →ₗ[ℂ] Sq O)
    (ht : ∀ A, A.IsHermitian → (T A).IsHermitian) (A : Sq D) :
    T Aᴴ = (T A)ᴴ := by
  have hp : (A+Aᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hm : (Complex.I • (A-Aᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have h := (ht _ hp).eq
  have g := congrArg (fun Z : Sq O => (-Complex.I) • Z) (ht _ hm).eq
  rw [map_add,conjTranspose_add] at h
  rw [map_smul,map_sub,conjTranspose_smul,conjTranspose_sub,Complex.star_def,Complex.conj_I,
    smul_smul,smul_smul,neg_mul_neg,neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_one_smul] at g
  have hu : (2:ℂ) • T Aᴴ = (2:ℂ) • (T A)ᴴ := by
    rw [two_smul,two_smul]
    linear_combination (norm := abel) g - h
  exact (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)) hu

end NoncommutingTargetRates
