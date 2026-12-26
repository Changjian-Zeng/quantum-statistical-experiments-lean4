import EdgeOrder
import AnchorExtract

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem edge_channel (Φ : CPTPMap I G) {A B : Sq I} {C D : Sq G} {u v : ℝ}
    (ab : A ≤ exp u • B) (ac : Φ.apply A = C) (bd : Φ.apply B ≤ exp v • D) :
    C ≤ exp (u+v) • D := by
  have h := Φ.apply_posSemidef (Matrix.le_iff.mp ab)
  rw [CPTPMap.apply_sub,ac,← Complex.coe_smul,CPTPMap.apply_smul,Complex.coe_smul] at h
  rw [exp_add,← smul_smul]
  exact (Matrix.le_iff.mpr h).trans (smul_le_smul_of_nonneg_left bd (exp_pos _).le)

theorem edge_above (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (t : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    {c d : ℝ} (h : Z 1 ≤ exp c • Z 0) (lt : fcLimit Z Y {1} < d) :
    Y 1 ≤ exp (c + d) • Y 0 := by
  obtain ⟨n,hn,aa⟩ := anchor_above hz hy t lt
  obtain ⟨Φ,e1,e0⟩ := exact_estimate (fcBlock_state hz n) (fcBlock_state hy n) aa
  apply edge_root (hy 1).1 (hy 0).1 hn
  rw [add_mul]
  exact edge_channel Φ (edge_power (hz 1).1 (hz 0).1 h n) e1 e0

end AnchorLift
#print axioms AnchorLift.edge_channel
#print axioms AnchorLift.edge_above
