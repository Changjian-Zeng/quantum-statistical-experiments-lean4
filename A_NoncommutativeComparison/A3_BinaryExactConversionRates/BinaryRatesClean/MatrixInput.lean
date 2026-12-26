import SplitAction

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

def twin (D : Type) [DecidableEq D] : Sq (D × D) :=
  vecProj (fun i => if i.1 = i.2 then 1 else 0)

omit [Fintype D] in
theorem twin_pos : (twin D).PosSemidef :=
  vecProj_posSemidef _

omit [Fintype D] in
theorem twin_block (i j : D) :
    (twin D).submatrix (Prod.mk i) (Prod.mk j) = Matrix.single i j 1 := by
  ext a b : 1
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [twin,vecProj_apply,ha,hb]

theorem lift_twin (L : CPMap D O) :
    (liftCP D L).apply (twin D) = choiOnPairs L.toLinearMap := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [liftCP_apply,twin_block]
  rfl

theorem cp_of_matrix {H : Sq (D × O)} (hh : H.PosSemidef) :
    ∃ L : CPMap D O, (liftCP D L).apply (twin D) = H := by
  let A := CFC.sqrt H
  let e := Fintype.equivFin (D × O)
  have hA : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have h : A * Aᴴ = H := by
    rw [hA.eq]
    exact CFC.sqrt_mul_sqrt_self _ hh.nonneg
  let L : CPMap D O := ⟨Fintype.card (D × O),fun k => Matrix.of fun i j => A (j,i) (e.symm k)⟩
  refine ⟨L,?_⟩
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [liftCP_apply,twin_block,CPMap.apply,Matrix.sum_apply]
  change (∑ k : Fin (Fintype.card (D × O)), _) = _
  rw [← e.sum_comp,← h,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [L,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

omit [Fintype O] [DecidableEq O] in
theorem units_ext {T S : Sq D →ₗ[ℂ] Sq O}
    (h : ∀ i j, T (Matrix.single i j 1) = S (Matrix.single i j 1)) : T = S := by
  apply LinearMap.ext
  intro X
  have he : (∑ i, ∑ j, X i j • Matrix.single i j (1:ℂ)) = X := by
    ext a b : 1
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [← he]
  simp only [map_sum,map_smul,h]

end JointLift
#print axioms JointLift.twin
#print axioms JointLift.twin_pos
#print axioms JointLift.twin_block
#print axioms JointLift.lift_twin
#print axioms JointLift.cp_of_matrix
#print axioms JointLift.units_ext
