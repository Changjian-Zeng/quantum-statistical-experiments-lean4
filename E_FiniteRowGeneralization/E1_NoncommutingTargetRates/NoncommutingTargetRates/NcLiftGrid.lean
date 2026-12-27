import NcExtend

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

scoped notation "Grid" => (fun {U : Type} [DecidableEq U] (L : Sq U →ₗ[ℂ] Sq U) =>
  Matrix.of fun (a b : U × U) => L (Matrix.single (Prod.fst b) (Prod.snd b) 1)
    (Prod.fst a) (Prod.snd a))
scoped notation "GridEval" => (fun {U : Type} [Fintype U] (F : Sq (U × U)) (A : Sq U) =>
  Matrix.of fun i j => ∑ b : U × U, F (i,j) b * A (Prod.fst b) (Prod.snd b))

omit [DecidableEq U] in
theorem grid_add (F : Sq (U × U)) (A B : Sq U) :
    GridEval F (A+B) = GridEval F A + GridEval F B := by
  ext
  simp only [of_apply,Matrix.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq U] in
theorem grid_smul (F : Sq (U × U)) (c : ℂ) (A : Sq U) :
    GridEval F (c • A) = c • GridEval F A := by
  ext x y
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

scoped notation "GridMap" => (fun {U : Type} [Fintype U] (F : Sq (U × U)) =>
    (LinearMap.mk (AddHom.mk (GridEval F) (grid_add F)) (grid_smul F) : Sq U →ₗ[ℂ] Sq U))

omit [DecidableEq U] in
theorem grid_apply (F : Sq (U × U)) (A : Sq U) (i j : U) :
    GridMap F A i j = ∑ b : U × U, F (i,j) b * A b.1 b.2 := rfl

theorem grid_one : GridMap (1 : Sq (U × U)) = LinearMap.id := by
  apply LinearMap.ext
  intro A
  ext i j
  rw [grid_apply]
  simp [Matrix.one_apply,ite_mul]

omit [Fintype U] in
theorem grid_id : Grid (LinearMap.id : Sq U →ₗ[ℂ] Sq U) = 1 := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [Matrix.one_apply,Matrix.single_apply,eq_comm]

theorem grid_inverse (F : Sq (U × U)) : Grid (GridMap F) = F := by
  ext ⟨i,j⟩ ⟨a,b⟩
  change GridMap F (single a b 1) i j = _
  rw [grid_apply]
  simp [Matrix.single_apply,Fintype.sum_prod_type,ite_and]

theorem grid_recover (C : Sq U →ₗ[ℂ] Sq U) : GridMap (Grid C) = C := by
  apply LinearMap.ext
  intro A
  ext i j
  rw [grid_apply]
  conv_rhs => rw [← unit_expansion A]
  simp only [of_apply,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem lift_grid_entry (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (F : Sq (U × U))
    (x y : (U ⊕ Q) × (U ⊕ Q)) :
    Grid (LiftMap Q h (GridMap F)) x y =
    LiftU h (GridMap F) (single y.1 y.2 1) x.1 x.2 := rfl

theorem lift_grid_sum (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (F G : Sq (U × U)) :
    Grid (LiftMap Q h (GridMap (F+G))) =
      Grid (LiftMap Q h (GridMap F)) + Grid (LiftMap Q h (GridMap G)) := by
  have hadd (A) : GridMap (F+G) A = GridMap F A + GridMap G A := by
    ext i j
    rw [Matrix.add_apply,grid_apply,grid_apply,grid_apply]
    simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  ext x y
  rw [Matrix.add_apply,lift_grid_entry,lift_grid_entry,lift_grid_entry]
  simp only [hadd]
  simp only [inset_add,trace_add,add_smul,Matrix.add_apply]
  abel

theorem lift_grid_scale (Q : Type) [Fintype Q] [DecidableEq Q] (h : U)
    (c : ℂ) (F : Sq (U × U)) :
    Grid (LiftMap Q h (GridMap (c • F))) = c • Grid (LiftMap Q h (GridMap F)) := by
  have hscale (A) : GridMap (c • F) A = c • GridMap F A := by
    ext i j
    rw [Matrix.smul_apply,grid_apply,grid_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  ext x y
  rw [Matrix.smul_apply,lift_grid_entry,lift_grid_entry]
  simp only [hscale]
  simp only [inset_smul,trace_smul,smul_eq_mul,mul_smul,Matrix.add_apply,
    Matrix.smul_apply,mul_add]

scoped notation "LiftSlot" => (fun (Q : Type) {U : Type} [Fintype U] [DecidableEq U]
    [Fintype Q] [DecidableEq Q] (h : U) =>
  (LinearMap.mk (AddHom.mk (fun F => Grid (LiftMap Q h (GridMap F))) (lift_grid_sum Q h))
    (lift_grid_scale Q h) : Sq (U × U) →ₗ[ℂ] Sq ((U ⊕ Q) × (U ⊕ Q))))

theorem lift_slot_apply (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) (F : Sq (U × U)) :
    LiftSlot Q h F = Grid (LiftMap Q h (GridMap F)) := rfl

theorem lift_slot_one (Q : Type) [Fintype Q] [DecidableEq Q] (h : U) :
    LiftSlot Q h 1 = 1 := by
  rw [lift_slot_apply,grid_one,lift_identity,grid_id]

end NoncommutingTargetRates
