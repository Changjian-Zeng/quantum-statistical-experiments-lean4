import NcLiftGrid

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {I O D : Type} {m : ℕ} [Fintype D] [Fintype I]

scoped notation "ActionFn" => (fun {m : ℕ} {D I O : Type} [Fintype D] [Fintype I]
    (T : Super m D I O) (A : Sq (Space m D I)) =>
    Matrix.of fun x y : Space m D O =>
    ∑ v : OpIndex m D I, T (Equiv.symm (opPair m D O) (x,y)) v *
      A (Prod.fst (opPair m D I v)) (Prod.snd (opPair m D I v)))

theorem action_add (T : Super m D I O) (A B : Sq (Space m D I)) :
    ActionFn T (A+B) = ActionFn T A + ActionFn T B := by
  ext
  simp only [of_apply,Matrix.add_apply,mul_add,sum_add_distrib]

theorem action_smul (T : Super m D I O) (c : ℂ) (A : Sq (Space m D I)) :
    ActionFn T (c • A) = c • ActionFn T A := by
  ext
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

scoped notation "ActionMap" => (fun {m : ℕ} {D I O : Type} [Fintype D] [Fintype I]
    (T : Super m D I O) =>
    (LinearMap.mk (AddHom.mk (ActionFn T) (action_add T)) (action_smul T) :
      Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O)))

theorem action_apply (T : Super m D I O) (A : Sq (Space m D I)) (x y : Space m D O) :
    ActionMap T A x y = ∑ v, T ((opPair m D O).symm (x,y)) v *
      A (opPair m D I v).1 (opPair m D I v).2 := rfl

variable [DecidableEq D] [DecidableEq I]

theorem action_grid (T : Super m D I O) :
    SuperMat m D I O (ActionMap T) = T := by
  ext x y
  change ActionMap T _ _ _ = _
  rw [action_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  rw [sum_eq_single y]
  · simp
  · intro b _ hb
    have hn : ¬ ((opPair m D I y).1 = (opPair m D I b).1 ∧
        (opPair m D I y).2 = (opPair m D I b).2) :=
      fun he => hb ((opPair m D I).injective (Prod.ext he.1 he.2)).symm
    simp [hn]
  · simp

theorem action_recover (T : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O)) :
    ActionMap (SuperMat m D I O T) = T := by
  apply super_injective m D I O
  rw [action_grid]

end NoncommutingTargetRates
