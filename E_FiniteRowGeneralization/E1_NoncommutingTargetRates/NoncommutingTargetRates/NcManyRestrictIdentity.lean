import NcAction

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

theorem super_id (m : ℕ) (D I : Type) [DecidableEq D] [DecidableEq I] :
    SuperMat m D I I LinearMap.id = 1 := by
  ext x y
  simp only [of_apply,LinearMap.id_apply,Matrix.single_apply,Matrix.one_apply]
  have hh : ((opPair m D I y).1 = (opPair m D I x).1 ∧
      (opPair m D I y).2 = (opPair m D I x).2) ↔ x = y :=
    ⟨fun h => (opPair m D I).injective (Prod.ext h.1 h.2).symm,fun h => by rw [h]; simp⟩
  simp only [hh]

theorem super_tensor_one (m : ℕ) (D I : Type) [DecidableEq D] [DecidableEq I] :
    SuperTensor (fun _ : Fin m => (1 : Sq (D × D))) (1 : Sq (I × I)) = 1 := by
  ext x y
  simp only [of_apply,Matrix.one_apply]
  by_cases he : x = y
  · simp [he]
  rw [ite_eq_right he]
  by_cases hr : x.2 = y.2
  · have hn : ∃ i, x.1 i ≠ y.1 i := by
      by_contra! h
      exact he (Prod.ext (funext h) hr)
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),mul_zero]
  rw [ite_eq_right hr,zero_mul]

theorem many_extend_one (m : ℕ) (I Q : Type) [DecidableEq I]
    [Fintype Q] [DecidableEq Q] (u : U) :
    ExtendSlots (LiftSlot Q u) (1 : Super m U I I) = 1 := by
  rw [← super_tensor_one m U I,extend_tensor]
  simp only [lift_slot_one]
  exact super_tensor_one m (U ⊕ Q) I

theorem many_identity (m : ℕ) (I Q : Type) [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q] (u : U) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperMat m U I I LinearMap.id)) = LinearMap.id := by
  rw [super_id,many_extend_one,← super_id m (U ⊕ Q) I,action_recover]

end NoncommutingTargetRates
