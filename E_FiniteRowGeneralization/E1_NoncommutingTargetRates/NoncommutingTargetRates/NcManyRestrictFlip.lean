import NcManyRestrictRange

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

def flipOp (x : OpIndex m D I) : OpIndex m D I :=
  (fun i => (x.1 i).swap,x.2.swap)

scoped notation "FlipGrid" => (fun {D I : Type} (F : Matrix (D × D) (I × I) ℂ) =>
  Matrix.of fun x y => star (F (Prod.swap x) (Prod.swap y)))

scoped notation "FlipSuper" => (fun {m : ℕ} {D I O : Type} (T : Super m D I O) =>
  Matrix.of fun x y => star (T (flipOp x) (flipOp y)))

omit [DecidableEq D] in
theorem flip_grid_apply (F : Sq (D × D)) (A : Sq D) :
    GridMap (FlipGrid F) A = (GridMap F Aᴴ)ᴴ := by
  ext i j
  rw [grid_apply,Matrix.conjTranspose_apply,grid_apply,star_sum]
  symm
  refine ((Equiv.prodComm D D).sum_comp _).symm.trans ?_
  refine sum_congr rfl fun x _ => ?_
  simp [star_mul',Matrix.conjTranspose_apply]

omit [DecidableEq Q] in
theorem flip_lift (u : U) (F : Sq (U × U)) (A : Sq (U ⊕ Q)) :
    LiftMap Q u (GridMap (FlipGrid F)) A =
      (LiftMap Q u (GridMap F) Aᴴ)ᴴ := by
  have he : (MixU U)ᴴ = MixU U := by simp
  conv_rhs =>
    rw [lift_apply,conjTranspose_add,conjTranspose_smul,conjTranspose_sub,
      conjTranspose_conjTranspose,inset_star,inset_star,pull_star,conjTranspose_conjTranspose]
  rw [lift_apply,flip_grid_apply,flip_grid_apply,he,trace_conjTranspose]

theorem lift_flip_grid (Q : Type) [Fintype Q] [DecidableEq Q] (u : U) (F : Sq (U × U)) :
    LiftSlot Q u (FlipGrid F) = FlipGrid (LiftSlot Q u F) := by
  rw [lift_slot_apply,lift_slot_apply]
  ext x y
  change LiftMap Q u (GridMap (FlipGrid F)) (single y.1 y.2 1) x.1 x.2 = _
  rw [flip_lift,Matrix.conjTranspose_single,star_one]
  rfl

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem flip_super_tensor (F : Fin m → Sq (D × D)) (R : Matrix (O × O) (I × I) ℂ) :
    FlipSuper (SuperTensor F R) = SuperTensor (fun i => FlipGrid (F i)) (FlipGrid R) := by
  ext x y
  simp only [of_apply,star_mul',star_prod]
  rfl

end NoncommutingTargetRates
