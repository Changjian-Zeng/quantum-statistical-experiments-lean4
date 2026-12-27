import NcManyRestrictIdentity
import NcManyRestrictHermitian

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

theorem many_hermitian (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O))
    (ht : ∀ A, A.IsHermitian → (T A).IsHermitian)
    (A : Sq (Space m (U ⊕ Q) I)) (ha : A.IsHermitian) :
    (ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) A).IsHermitian := by
  rw [Matrix.IsHermitian,← many_star Q u T (linear_star_of_hermitian T ht),ha.eq]

theorem many_corner (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O)) (A : Sq (Space m U I)) :
    (ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) (ManyInset Q A)).submatrix
      (manyIn Q) (manyIn Q) = T A := by
  rw [many_restrict]
  ext x y
  exact many_inset_inside _ _ _

theorem many_support (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O)) (A : Sq (Space m U I))
    (x y : Space m (U ⊕ Q) O)
    (ha : x ∉ Set.range (manyIn Q : Space m U O → _) ∨
      y ∉ Set.range (manyIn Q : Space m U O → _)) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) (ManyInset Q A) x y = 0 := by
  rw [many_restrict]
  exact many_inset_away _ _ _ ha

end NoncommutingTargetRates
