import NestRateRows
import PinTableOptimum

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

theorem physical_table :
    (weakPlain X (Y 0) (Y 1) ↔ weakAux X (Y 0) (Y 1)) ∧
    (weakPlain X (Y 0) (Y 1) ↔ Y 0 = Y 1 ∨
      (X 0 ≠ X 1 ∧ compatible X Y ∧
        ∀ k : Family (pack hx), limitRead (readout k) (pack hy) ≤
          limitRead (readout k) (pack hx))) ∧
    (weakAux X (Y 0) (Y 1) ↔ ∀ f : M → ℝ≥0∞,
      Gauge R f → LowerLift f → f (pack hy) ≤ f (pack hx)) ∧
    (weakPlain X (Y 0) (Y 1) ↔ ∀ d : D, 1 < PinnedRates.tableQuantumValue hx
      (mixed_state (hy 0) (hy 1) d.property)) := by
  obtain ⟨a,b,c⟩ := weak_comparison hx (hy 0) (hy 1)
  refine ⟨a,b.trans ?_,(a.symm.trans b).trans ?_,c.trans ?_⟩
  · simpa only [ENNReal.ofReal_one,one_mul] using weak_table hx hy (r:=1) one_pos
  · simpa only [ENNReal.ofReal_one,one_mul] using universal_weak hx hy (r:=1) one_pos
  · refine forall_congr' fun d => ?_
    rw [(PinnedRates.table_optimal hx (mixed_state (hy 0) (hy 1) d.property)).rate]

theorem fixed_face (h : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin) :
    weakValue X (Y 0) (Y 1) = PinnedRates.tableQuantumValue hx hy ∧
    weakValue X (Y 0) (Y 1) = asymptoticRateOf (plainBlocks X Y) ∧
    weakValue X (Y 0) (Y 1) = asymptoticRateOf (overlapBlocks X Y) ∧
    (weakAux X (Y 0) (Y 1) ↔ 1 ≤ PinnedRates.tableQuantumValue hx hy) ∧
    ∀ f : M → ℝ≥0∞, Gauge R f → limitRead f (pack hy) = f (pack hy) := by
  have q := PinnedRates.table_optimal hx hy
  have e := face_value hx hy h
  have u := e.trans q.rate
  refine ⟨u,e,u.trans q.auxiliary.symm,?_,fun _ g => limit_on_face g (face_returns hy h)⟩
  rw [weak_equivalent hx (hy 0) (hy 1),critical_value hx (hy 0) (hy 1),u]

theorem rates :
    asymptoticRateOf (plainBlocks X Y) =
      sInf (ratios (fun f : FullSet => f.val (pack hx)) (fun f => f.val (pack hy))) ∧
    weakValue X (Y 0) (Y 1) =
      sInf (ratios (fun f : RegularSet => f.val (pack hx)) (fun f => f.val (pack hy))) ∧
    weakValue X (Y 0) (Y 1) = ⨅ d : D, ⨆ e : D, PinnedRates.tableQuantumValue
      (mixed_state (hx 0) (hx 1) e.property) (mixed_state (hy 0) (hy 1) d.property) := by
  refine ⟨ordinary_infimum hx hy,regular_infimum hx hy,?_⟩
  rw [weak_value_nested hx (hy 0) (hy 1)]
  exact iInf_congr fun d => iSup_congr fun e => (PinnedRates.table_optimal
    (mixed_state (hx 0) (hx 1) e.property) (mixed_state (hy 0) (hy 1) d.property)).rate

end NestTensor
#print axioms NestTensor.physical_table
#print axioms NestTensor.fixed_face
#print axioms NestTensor.rates
