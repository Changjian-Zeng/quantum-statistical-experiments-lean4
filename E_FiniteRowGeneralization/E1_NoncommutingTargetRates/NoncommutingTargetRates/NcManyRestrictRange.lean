import NcManyRestrictAction

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

theorem many_restrict_super (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Super m U I O) (A : Sq (Space m U I)) :
    ActionMap (ExtendSlots (LiftSlot Q u) T) (ManyInset Q A) =
      ManyInset Q (ActionMap T A) := by
  let L := ExtendMap m I O (LiftSlot Q u)
  change ActionMap (L T) _ = _
  have ht (a : Atom m U I O) :
      ActionMap (L (AtomMat a)) (ManyInset Q A) = ManyInset Q (ActionMap (AtomMat a) A) :=
    many_restrict_simple u (fun i => LetterMat (a.1 i)) (single a.2.1 a.2.2 1) A
  rw [← basis_atom_sum T,map_sum,action_sum_super,action_sum_super,many_inset_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,action_smul_super,action_smul_super,many_inset_smul,ht]

theorem many_restrict (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Sq (Space m U I) →ₗ[ℂ] Sq (Space m U O)) (A : Sq (Space m U I)) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I O T)) (ManyInset Q A) =
      ManyInset Q (T A) := by
  rw [many_restrict_super,action_recover]

end NoncommutingTargetRates
