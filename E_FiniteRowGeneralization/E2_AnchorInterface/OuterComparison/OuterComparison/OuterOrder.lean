import OuterComparison.OuterCutProjection
import OuterComparison.OrderCut
import OuterComparison.OrderCutScale
import OuterComparison.OuterPrepare
import OuterComparison.OuterGeometry
import RowSupport.CommonTransfer

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1000000

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ}

def OuterProjection (A P : Sq I) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P * A * P = 0 ∧ supportedIn (1-P) A

theorem outer_exists {A : Sq I} (ha : IsQuantumState A) : ∃ P, OuterProjection A P :=
  outer_cut_projection ha

def outerMass (P : Sq I) (X : τ → Sq I) (i : τ) : ℝ :=
  (P * X i * P).trace.re

def OuterRule (C : τ → Sq I) (B : τ → Sq J) : Prop :=
  (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
    ∀ i j (c : ℝ), 0 ≤ c → (c • C j - C i).PosSemidef → (c • B j - B i).PosSemidef

/-- No commuting hypothesis on the input states and their anchor. -/
theorem outer_comparison (hx : ∀ i, IsQuantumState (X i)) (hz : ∀ i, IsQuantumState (Z i))
    (hp : OuterProjection (X o) P) (hq : Q.IsHermitian) (eq : Q*Q=Q)
    (he : Q * Z o * Q = 0) (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin)
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)) :
    OuterRule (fun i => P * X i * P) (fun i => Q * Z i * Q) := by
  have sub (i j) := domain_of_range (hk i).1 (hk j).1 (hs i j).le
  obtain ⟨T,pos,tr,e⟩ := outer_cut hx hz hk o h (fun i => sub i o) hp.1 hp.2.1 hq eq hp.2.2.2 he
  have x (i) := (outer_mass_bounds (hx i) hp.1 hp.2.1).1
  have z (i) := (outer_mass_bounds (hz i) hq eq).1
  exact ⟨fun i => outer_trace_cancel (x i) (hk i) T tr (e i),
    fun i j _ hc hle => outer_order_cancel (x i) (x j) (z i) (z j)
      (hk i) (hk j) (sub i j) T pos (e i) (e j) hc hle⟩

/-- The hypotheses on the two families are different. The outer inputs are
proportional and the interior part of each target is a multiple of the anchor. -/
structure OuterModel (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I) (Q : Sq J) : Prop where
  input : ∀ i, IsQuantumState (X i)
  target : ∀ i, IsQuantumState (Y i)
  sourceProjection : OuterProjection (X o) P
  targetProjection : OuterProjection (Y o) Q
  proportional : ∃ A : Sq I, ∀ i, P * X i * P = outerMass P X i • A
  interior : ∀ i, Y i = (1 - (Q * Y i * Q).trace.re) • Y o + Q * Y i * Q

theorem outer_factor (m : OuterModel X Y o P Q)
    (hz : ∀ i, IsQuantumState (Z i))
    (h : OuterRule (fun i => P * X i * P) (fun i => Q * Z i * Q)) :
    ∃ D ∈ outerDomain Q, ∀ i, Q * Z i * Q = outerMass P X i • D := by
  obtain ⟨A,ha⟩ := m.proportional
  obtain ⟨u,ep,_,_⟩ := m.sourceProjection
  obtain ⟨v,eq,_,_⟩ := m.targetProjection
  have fix (i) : Q * (Q * Z i * Q) * Q = Q * Z i * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.mul_assoc, eq]
  obtain ⟨D,hd,he,ht,hi⟩ := outer_shared_shape (C := fun i => P * X i * P)
    (B := fun i => Q * Z i * Q) (p := outerMass P X)
    (fun i => (outer_mass_bounds (hz i) v eq).1) fix
    (fun i => (outer_mass_bounds (m.input i) u ep).2.1) ha h.1 h.2
  exact ⟨D,⟨hd,ht,he⟩,hi⟩

end QuantumCommon
