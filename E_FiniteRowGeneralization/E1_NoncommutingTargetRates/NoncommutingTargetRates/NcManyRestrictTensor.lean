import NcAction
import NcFloorShuffle
import NcDecodeMatrix

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

omit [Fintype D] [Fintype I] in
theorem space_unit_tensor (x y : Space m D I) :
    single x y (1:ℂ) =
      FloorTensor (fun i => single (x.1 i) (y.1 i) 1) (single x.2 y.2 1) := by
  ext u v
  change single x y (1:ℂ) u v = single x.2 y.2 (1:ℂ) u.2 v.2 *
    (∏ i, single (x.1 i) (y.1 i) (1:ℂ) (u.1 i) (v.1 i))
  by_cases h : x = u ∧ y = v
  · simp [h.1,h.2]
  rw [Matrix.single_apply,ite_eq_right h]
  by_cases he : x.2 = u.2 ∧ y.2 = v.2
  · have hb : ∃ i, ¬(x.1 i = u.1 i ∧ y.1 i = v.1 i) := by
      by_contra! ha
      exact h ⟨Prod.ext (funext fun i => (ha i).1) he.1,
        Prod.ext (funext fun i => (ha i).2) he.2⟩
    obtain ⟨i,hi⟩ := hb
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]
  rw [Matrix.single_apply,ite_eq_right he,zero_mul]

omit [DecidableEq D] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem action_tensor (F : Fin m → Sq (D × D)) (R : Matrix (O × O) (I × I) ℂ)
    (A : Fin m → Sq D) (P : Sq I) :
    ActionMap (SuperTensor F R) (FloorTensor A P) =
      FloorTensor (fun i => GridMap (F i) (A i))
        (Matrix.of fun x y => ∑ r : I × I, R (x,y) r * P r.1 r.2) := by
  ext x y
  rw [action_apply,Fintype.sum_prod_type]
  simp only [of_apply,grid_apply]
  rw [Fintype.prod_sum,sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

omit [Fintype D] [Fintype I] [Fintype O] in
theorem super_unit_tensor (x : OpIndex m D O) (y : OpIndex m D I) :
    single x y (1:ℂ) = SuperTensor (fun i => single (x.1 i) (y.1 i) 1)
      (single x.2 y.2 1) :=
  (basis_atom_eq x y).symm

end NoncommutingTargetRates
