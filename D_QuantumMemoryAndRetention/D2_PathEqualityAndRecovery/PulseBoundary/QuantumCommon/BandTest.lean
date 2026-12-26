import QuantumCommon.BandRows
import QuantumCommon.TargetAngles

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m r d b N R : ℕ} {p q c s t w G H A E α κ δ a D ε J : ℝ}
    {I : Type} [Fintype I]

def bandCentral (m : ℕ) (p q c s t w a J : ℝ) (R : ℕ) : Prop :=
  ∀ b : Fin (m/2+1), targetMass c s (m-2*b.val)
    (targetSlots p m (fun x => t-a < x ∧ x ≤ t+R) b)
    (targetSlots q m (fun x => x ≤ w+R) b) ≤ J^2

def bandLow (m : ℕ) (p q c s t w a δ : ℝ) (R : ℕ) : Prop :=
  ∀ b : Fin (m/2+1), targetMass c s (m-2*b.val)
    (targetSlots p m (fun x => x ≤ t-a) b)
    (targetSlots q m (fun x => x ≤ w+R) b) ≤ δ^2

def bandHigh (m : ℕ) (p q c s t w G κ α : ℝ) (R N : ℕ) : Prop :=
  ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j →
    ∃ g : Fin (m/2+1) → ℝ, (∀ b, g b ∈ Set.Icc (0:ℝ) 1) ∧ ∑ b, g b ≤ G ∧
    ∀ b, targetMass c s (m-2*b.val)
      (targetSliceSlots p m t (t+N) l b) (targetSliceSlots q m w (w+N) j b) ≤
      (κ * Real.exp (α*((l:ℝ)+j)) * g b)^2

def bandTest (n m b : ℕ) (p q c s t w a J D : ℝ) (R : ℕ) (ε : Bool → ℝ) : Prop :=
  ∃ (N : ℕ) (H A E G κ α δ : ℝ),
    R ≤ N ∧ α < 1/2 ∧ 0 ≤ H ∧ 0 ≤ A ∧ 0 ≤ E ∧ 0 ≤ κ ∧ 0 ≤ δ ∧
    (b:ℝ) ≤ H^2 ∧ H^2 ≤ A^2 ∧
    bandRow n m p t (ε false) N A E G ∧ bandRow n m q w (ε true) N A E G ∧
    bandCentral m p q c s t w a J R ∧ bandLow m p q c s t w a δ R ∧
    bandHigh m p q c s t w G κ α R N ∧
    2*E*H + 2*(κ*A*A)*waveRatio α^(R+1)/(1-waveRatio α)^2 + δ*H*H ≤ J*(D*b)

omit [Fintype I] in
theorem band_out_fixed (L : SpinPieces n m r) (x : I → spinSpace n → ℂ)
    (i : I × SpinIndex n m r) :
    (spinSeat m (bandLabel i) * (spinSeat m (bandLabel i))ᴴ) *ᵥ bandOut L x i =
      bandOut L x i := by
  unfold bandOut bandLabel
  rw [Matrix.mulVec_mulVec,band_spread_label]

end QuantumCommon
