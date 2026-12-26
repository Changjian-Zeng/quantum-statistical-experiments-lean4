import ChoiceRate

noncomputable section
namespace JointGrid
open WordFixed Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r R : ℝ}

theorem rate_empty [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z Y R) (hm : HasMeet Y) (u : Charts Z) [IsEmpty u.F]
    (hr : 0 ≤ r) (lt : r < R) : EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨a,b,ha,hb,lo,_,comp⟩ := square_pair hy hny sq hr lt
  obtain ⟨v⟩ := charts_exist Y
  refine rate_of_readings hz hy hnz hny h₀ h₁ ha hb comp hm
    (u := u) (v := v) (k₀ := 2) ?_ hr lo
  intro k _ hk f rd
  have h : IsEmpty (chartPacket u hz hk).D := ‹IsEmpty u.F›
  rw [rd.equal (packet_zero (slots_open hk) (chartPacket u hz hk)),
    read_zero (slots_open hk) rd,zero_pow ha.ne']
  exact pow_nonneg (read_nonneg (slots_open hk) rd _) b

end JointGrid
#print axioms JointGrid.rate_empty
