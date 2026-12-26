import MeshExact

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Set
open scoped MatrixOrder ComplexOrder

variable {I G I' G' : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype I'] [DecidableEq I'] [Fintype G'] [DecidableEq G']

theorem fcCost_transport_exact {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    {Z : Fin 2 → Sq I'} {W : Fin 2 → Sq G'} (pre : Exact X Z) (back : Exact Z X)
    (post : Exact Y W) (post_back : Exact W Y) (n : ℕ) (J : Finset (Fin 2)) :
    fcBlockCost X Y J n = fcBlockCost Z W J n := by
  exact fcCost_invariant (exact_power pre n) (exact_power back n)
    (exact_power post n) (exact_power post_back n) J

theorem transport_limit {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    {Z' : Fin 2 → Sq I'} {Y' : Fin 2 → Sq G'}
    {J : Finset (Fin 2)} (x : Exact Z Z') (u : Exact Z' Z)
    (y : Exact Y Y') (v : Exact Y' Y) :
    fcLimit Z Y J = fcLimit Z' Y' J := by
  unfold fcLimit
  have ec : ∀ n : ℕ, fcBlockCost Z Y J n = fcBlockCost Z' Y' J n :=
    fun n => fcCost_transport_exact x u y v n J
  have ef : (fun n : ℕ => fcBlockCost Z Y J n / n) =
      (fun n : ℕ => fcBlockCost Z' Y' J n / n) := by
    funext n
    rw [ec n]
  rw [ef]

theorem full_range {A B : Sq I} (p : A.PosDef) (q : B.PosDef) :
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
  have ea : LinearMap.range A.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr p.isUnit)
  have eb : LinearMap.range B.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr q.isUnit)
  apply le_antisymm
  · rw [ea, eb]
  · rw [ea, eb]

end AnchorLift
#print axioms AnchorLift.fcCost_transport_exact
#print axioms AnchorLift.transport_limit
#print axioms AnchorLift.full_range
