import GridConclusion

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

def baseState (u : Charts Z) : Sq u.F := u.Hᴴ * Z 0 * u.H

def GivenGrid (u : Charts Z) (v : Charts Y) (n : ℕ) (h g : ℝ) : Prop :=
  ∃ Γ : CPTPMap (Fin n → u.F) (Fin n → v.F),
    Γ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
    ∀ s, SignedNode h s → GridEstimate Γ (u.root n 1 s) (v.root n 1 s) n g s

def CompressedSamples (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n : ℕ) (h t : ℝ) : Prop :=
  ∃ (w : Charts (WordFixed.compressed Z n)) (u : Charts (WordFixed.compressed Y n))
    (Ψ : CPTPMap w.F u.F), Ψ.apply (baseState w) = baseState u ∧
    Sample Ψ (w.form 1) (u.form 1) h t

def PinnedGrid (u : Charts Z) (v : Charts Y) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M →
    ∃ n : ℕ, M ≤ n ∧ ∃ Γ : CPTPMap (Fin n → u.F) (Fin n → v.F),
      Γ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
      ∀ s, SignedNode (1/k) s →
        GridEstimate Γ (tensorPowerMat (CFC.sqrt (u.form 1 s)) n)
          (tensorPowerMat (CFC.sqrt (v.form 1 s)) n) n (4*η) s

end AnchorLift
#print axioms AnchorLift.baseState
#print axioms AnchorLift.GivenGrid
#print axioms AnchorLift.CompressedSamples
#print axioms AnchorLift.PinnedGrid
