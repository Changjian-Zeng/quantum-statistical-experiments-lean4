import NcManyRestrictInset

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

omit [DecidableEq D] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem action_sum_super {ι : Type} [Fintype ι] (a : ι → Super m D I O)
    (A : Sq (Space m D I)) :
    ActionMap (∑ i, a i) A = ∑ i, ActionMap (a i) A := by
  ext x y
  simp only [Matrix.sum_apply,action_apply,Finset.sum_mul]
  exact sum_comm

omit [DecidableEq D] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem action_smul_super (z : ℂ) (T : Super m D I O) (A : Sq (Space m D I)) :
    ActionMap (z • T) A = z • ActionMap T A := by
  ext x y
  rw [action_apply,Matrix.smul_apply,action_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

omit [Fintype Q] in
theorem many_inset_sum {ι : Type} [Fintype ι] (A : ι → Sq (Space m U I)) :
    ManyInset Q (∑ i, A i) = ∑ i, ManyInset Q (A i) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype Q] in
theorem many_inset_smul (z : ℂ) (A : Sq (Space m U I)) :
    ManyInset Q (z • A) = z • ManyInset Q A := by
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem lift_grid_restrict (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (F : Sq (U × U)) (A : Sq U) :
    GridMap (LiftSlot Q u F) (Inset Q A) = Inset Q (GridMap F A) := by
  rw [lift_slot_apply,grid_recover,lift_restrict]

theorem many_restrict_tensor (u : U) (F : Fin m → Sq (U × U)) (R : Matrix (O × O) (I × I) ℂ)
    (A : Fin m → Sq U) (P : Sq I) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperTensor F R)) (ManyInset Q (FloorTensor A P)) =
      ManyInset Q (ActionMap (SuperTensor F R) (FloorTensor A P)) := by
  rw [extend_tensor,many_inset_tensor,action_tensor,action_tensor,many_inset_tensor]
  exact congrArg (fun B => FloorTensor B (Matrix.of fun x y =>
    ∑ r : I × I, R (x,y) r * P r.1 r.2)) (funext fun i => lift_grid_restrict Q u (F i) (A i))

theorem many_restrict_simple (u : U) (F : Fin m → Sq (U × U)) (R : Matrix (O × O) (I × I) ℂ)
    (A : Sq (Space m U I)) :
    ActionMap (ExtendSlots (LiftSlot Q u) (SuperTensor F R)) (ManyInset Q A) =
      ManyInset Q (ActionMap (SuperTensor F R) A) := by
  rw [← unit_expansion A]
  simp only [many_inset_sum,many_inset_smul,map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [space_unit_tensor,many_restrict_tensor]

end NoncommutingTargetRates
