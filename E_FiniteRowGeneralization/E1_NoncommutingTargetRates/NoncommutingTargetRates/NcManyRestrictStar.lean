import NcManyRestrictFlip

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
variable {m : ℕ} {D I O : Type} [Fintype D] [Fintype I] [Fintype O]
    [DecidableEq D] [DecidableEq I] [DecidableEq O]

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem flip_super_sum {ι : Type} [Fintype ι] (T : ι → Super m D I O) :
    FlipSuper (∑ i, T i) = ∑ i, FlipSuper (T i) := by
  ext x y
  simp only [of_apply,Matrix.sum_apply,star_sum]

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem flip_super_smul (z : ℂ) (T : Super m D I O) :
    FlipSuper (z • T) = star z • FlipSuper T := by
  ext x y
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul,star_mul']

theorem extend_flip_super (Q : Type) [Fintype Q] [DecidableEq Q] (u : U)
    (T : Super m U I O) :
    ExtendSlots (LiftSlot Q u) (FlipSuper T) = FlipSuper (ExtendSlots (LiftSlot Q u) T) := by
  let L := ExtendMap m I O (LiftSlot Q u)
  have hh (F : Fin m → Sq (U × U)) (R : Matrix (O × O) (I × I) ℂ) :
      L (FlipSuper (SuperTensor F R)) = FlipSuper (L (SuperTensor F R)) := by
    change ExtendSlots (LiftSlot Q u) (FlipSuper (SuperTensor F R)) =
      FlipSuper (ExtendSlots (LiftSlot Q u) (SuperTensor F R))
    rw [flip_super_tensor,extend_tensor,extend_tensor,flip_super_tensor]
    exact congrArg (fun G => SuperTensor G (FlipGrid R)) (funext fun i => lift_flip_grid Q u (F i))
  change L (FlipSuper T) = FlipSuper (L T)
  rw [← basis_atom_sum T,map_sum,flip_super_sum,map_sum,flip_super_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [flip_super_smul,map_smul,map_smul,flip_super_smul]
  exact congrArg (star (T x.1 x.2) • ·) (hh (fun i => LetterMat ((basisAtom x.1 x.2).1 i))
    (single x.1.2 x.2.2 1))

omit [Fintype D] [Fintype I] [Fintype O] [DecidableEq O] in
theorem star_flip_super (T : Sq (Space m D I) →ₗ[ℂ] Sq (Space m D O))
    (h : ∀ A, T Aᴴ = (T A)ᴴ) :
    FlipSuper (SuperMat m D I O T) = SuperMat m D I O T := by
  ext x y
  let A := Matrix.single (opPair m D I y).1 (opPair m D I y).2 (1:ℂ)
  have he := congrArg (fun B => B (opPair m D O x).1 (opPair m D O x).2)
    (h Aᴴ).symm
  rw [conjTranspose_conjTranspose,show Aᴴ =
    Matrix.single (opPair m D I y).2 (opPair m D I y).1 (1:ℂ) by simp [A]] at he
  exact he

end NoncommutingTargetRates
