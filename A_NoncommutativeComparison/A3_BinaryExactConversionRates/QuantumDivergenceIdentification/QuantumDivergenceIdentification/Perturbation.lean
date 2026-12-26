import QuantumDivergenceIdentification.Operational

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open ArcRates PinnedRates
open CatalystCenterPetz (asymptoticRateOf)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))

def Perturb (Y : Fin 2 → Sq G)
    (P : ∀ (J : Type) [Fintype J] [DecidableEq J], (Fin 2 → Sq J) → Prop) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (V : Matrix J G ℂ) (A : Sq J),
      Vᴴ * V = 1 ∧ IsQuantumState A ∧
      (CFC.sqrt ((A - V*Y 0*Vᴴ)ᴴ * (A - V*Y 0*Vᴴ))).trace.re < ε ∧
      P J (binaryRows A (V*Y 1*Vᴴ))

theorem perturb_large :
    Perturb Y (fun _ _ _ Z => Large X Z) ↔ weakPlain X (Y 0) (Y 1) := by
  have q {J : Type} [Fintype J] [DecidableEq J] (Z : Fin 2 → Sq J) :
      Large X Z = EventuallyFloor (plainBlocks X Z) 1 := by
    change (∃ N : ℕ, ∀ n : ℕ, N ≤ n → plainBlocks X Z n n) = _
    simp [EventuallyFloor]
  unfold weakPlain
  simp_rw [← q]
  rfl

theorem perturbation :
    (Perturb Y (fun _ _ _ Z => Large X Z) ↔
      Perturb Y (fun _ _ _ Z => Catalytic X Z)) ∧
    (Perturb Y (fun _ _ _ Z => Large X Z) ↔
      ∀ d : NestCompact.D, 1 < tableQuantumValue hx
        (mixed_state (hy 0) (hy 1) d.property)) ∧
    (Perturb Y (fun _ _ _ Z => Catalytic X Z) ↔
      ∀ f : M → ℝ≥0∞, Gauge R f → LowerLift f → f (pack hy) ≤ f (pack hx)) ∧
    weakValue X (Y 0) (Y 1) = ⨅ d : NestCompact.D, ⨆ e : NestCompact.D,
      tableQuantumValue (mixed_state (hx 0) (hx 1) e.property)
        (mixed_state (hy 0) (hy 1) d.property) := by
  obtain ⟨a,_,c,d⟩ := physical_table hx hy
  exact ⟨perturb_large.trans a,perturb_large.trans d,c,(rates hx hy).2.2⟩

end QuantumDivergenceIdentification
