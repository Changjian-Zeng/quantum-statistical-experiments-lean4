import MeshExact

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem reverse_at_iff {s : ℝ} :
    FcAt (reverseRows Z) (reverseRows Y) {1} s ↔ FcAt Z Y {0} s := by
  constructor
  · rintro ⟨p,Φ,g⟩
    refine ⟨p,Φ,fun i => ?_⟩
    fin_cases i
    · simpa [reverseRows,fcMass] using g 1
    · simpa [reverseRows,fcMass] using g 0
  · rintro ⟨p,Φ,g⟩
    refine ⟨p,Φ,fun i => ?_⟩
    fin_cases i
    · simpa [reverseRows,fcMass] using g 1
    · simpa [reverseRows,fcMass] using g 0

theorem reverse_limit (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :
    fcLimit (reverseRows Z) (reverseRows Y) {1} = fcLimit Z Y {0} := by
  have t (n : ℕ) : fcBlockCost (reverseRows Z) (reverseRows Y) {1} n =
      fcBlockCost Z Y {0} n := by
    simp only [fcBlockCost,← reverse_block,fcCost,reverse_at_iff]
  simp only [fcLimit,t]

theorem both_meshes (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (k₀ : ℕ) :
    (MeshAt Z Y k₀ 0 ∧ MeshAt (reverseRows Z) (reverseRows Y) k₀ 0) ↔
      (fcLimit Z Y {0} = 0 ∧ fcLimit Z Y {1} = 0) := by
  have x := reverse_state hz
  have y := reverse_state hy
  have h := (fcLimit_spec x y (fcAt_one_of_range x y f.le)).2.1
  have k := (fcLimit_spec hz hy (fcAt_one_of_range hz hy f.ge)).2.1
  rw [mesh_iff hz hy e.le f.le k₀ le_rfl,mesh_iff x y e.ge f.ge k₀ le_rfl,
    reverse_twice,reverse_twice,← reverse_limit]
  exact and_congr ⟨fun p => le_antisymm p h, fun p => p.le⟩
    ⟨fun p => le_antisymm p k, fun p => p.le⟩

end AnchorLift
#print axioms AnchorLift.reverse_at_iff
#print axioms AnchorLift.reverse_limit
#print axioms AnchorLift.both_meshes
