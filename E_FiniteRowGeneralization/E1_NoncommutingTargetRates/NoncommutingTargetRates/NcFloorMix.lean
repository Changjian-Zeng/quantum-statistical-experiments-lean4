import NcFloorCP

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

scoped notation "FloorMix" => (fun (Q : Type) {U R ι κ : Type} {m : ℕ}
    [Fintype U] [Fintype Q] [Fintype ι] [Fintype κ] [DecidableEq U] [DecidableEq Q]
    [DecidableEq R] (h : U) (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ)
    (T : ι → κ → Super m U R Unit) =>
    (∑ i, (q i : ℂ) • (FloorSuper m U Q R γ -
      ∑ j, (p i j : ℂ) • ExtendSlots (LiftSlot Q h) (T i j)) : Super m (U ⊕ Q) R Unit))

variable {U Q R ι κ : Type} [Fintype U] [Fintype Q] [Fintype ι] [Fintype κ]
    [DecidableEq U] [DecidableEq Q] [DecidableEq R] {m : ℕ}

theorem floor_mix_apply (Q : Type) [Fintype Q] [DecidableEq Q]
    (h : U) (γ : ℝ) (q : ι → ℝ) (p : ι → κ → ℝ) (T : ι → κ → Super m U R Unit) :
    FloorMix Q h γ q p T = ∑ i, (q i : ℂ) • (FloorSuper m U Q R γ -
      ∑ j, (p i j : ℂ) • ExtendSlots (LiftSlot Q h) (T i j)) := rfl

end NoncommutingTargetRates
