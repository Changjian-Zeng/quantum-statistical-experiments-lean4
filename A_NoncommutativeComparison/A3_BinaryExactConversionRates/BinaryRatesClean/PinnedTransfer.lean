import PinnedRelease
import BaseTensor
import MeshExact

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

open JointGrid
variable {k₀ : ℕ} {u : Charts Z} {v : Charts Y} {c : ℝ}

def weakRoot (u : Charts Z) (k : ℕ) (l : WeakSlots k) : Sq u.F :=
  CFC.sqrt (u.form 1 l.val)

def PinnedPlan (u : Charts Z) (v : Charts Y) (k₀ : ℕ) (c : ℝ) : Prop :=
  ∀ k, k₀ ≤ k → 2 ≤ k → ∀ t : ℝ, c < t →
    PinnedAux (baseState u) (baseState v) (weakRoot u k) (weakRoot v k) (weakPower k) t

def GridLevel (u : Charts Z) (v : Charts Y) (k₀ : ℕ) (c : ℝ) : Prop :=
  ∀ k, k₀ ≤ k → 2 ≤ k → ∀ t : ℝ, c < t → ∀ M : ℕ, 0 < M →
    ∃ n : ℕ, M ≤ n ∧ ∃ Γ : CPTPMap (Fin n → u.F) (Fin n → v.F),
      Γ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
      ∀ s, SignedNode (1/k) s →
        GridEstimate Γ (tensorPowerMat (CFC.sqrt (u.form 1 s)) n)
          (tensorPowerMat (CFC.sqrt (v.form 1 s)) n) n (4*t) s

theorem plan_level (p : PinnedPlan u v k₀ c) : GridLevel u v k₀ c := by
  intro k ge kt t ht M _
  let _ := weak_finite kt
  obtain ⟨w,lo,hi⟩ := exists_between ht
  obtain ⟨n,le,Γ,a,g⟩ := ((eventually_ge_atTop M).and
    (remove_pinned (weak_open kt) hi (p k ge kt w lo))).exists
  refine ⟨n,le,Γ,a,fun s hs => ?_⟩
  apply point_grid.mp
  rw [show 4*t/4 = t by ring]
  exact (g ⟨s,hs⟩).plain (weak_open kt ⟨s,hs⟩).2.1

theorem plan_grid (p : PinnedPlan u v k₀ 0) : PinnedGrid u v k₀ :=
  plan_level p

end AnchorLift
#print axioms AnchorLift.weakRoot
#print axioms AnchorLift.PinnedPlan
#print axioms AnchorLift.GridLevel
#print axioms AnchorLift.plan_level
#print axioms AnchorLift.plan_grid
