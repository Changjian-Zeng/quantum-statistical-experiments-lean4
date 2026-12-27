import Mathlib
import Base
import QuantumCommon.Operational

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I D T : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def CommonCatalytic (X : T → Sq I) (Y : T → Sq D) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

def CatalyticDim (X : T → Sq I) (Y : T → Sq D) (d : ℕ) : Prop :=
  ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : T → Sq G),
    Fintype.card G = d ∧ (∀ i, IsQuantumState (K i)) ∧
    (∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

theorem catalytic_iff_dim (X : T → Sq I) (Y : T → Sq D) :
    CommonCatalytic X Y ↔ ∃ d, CatalyticDim X Y d := by
  constructor
  · rintro ⟨G, f, d, K, h⟩
    exact ⟨_, G, f, d, K, rfl, h⟩
  · rintro ⟨_, G, f, d, K, _, h⟩
    exact ⟨G, f, d, K, h⟩

end ArithmeticCriticalObstruction

