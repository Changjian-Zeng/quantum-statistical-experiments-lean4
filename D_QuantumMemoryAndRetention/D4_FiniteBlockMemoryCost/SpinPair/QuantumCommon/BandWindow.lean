import QuantumCommon.BandTest
import QuantumCommon.TargetEnvelope
import QuantumCommon.SourceGaussian

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m r d b N R : ℕ} {p q c s t w G H A E α κ δ a D ε J : ℝ}
    {I : Type} [Fintype I]

def bandFactor (m : ℕ) (p q c s t w : ℝ) (b : Fin (m/2+1)) (J : ℝ) : Prop :=
  targetLowerMass p q c s m b t w ≤ J^2

theorem band_factor {a d W : ℝ} (b : Fin (m/2+1))
    (ha : 0 < a) (hd : 0 < d) (hw : 1 ≤ W)
    (hp : d ≤ spinSlope p) (hq : d ≤ spinSlope q)
    (hm : ∀ i ≤ m-2*b.val, spinEnergy p m b.val + spinSlope p*i ≤ t →
      ∀ j ≤ m-2*b.val, spinEnergy q m b.val + spinSlope q*j ≤ w →
      |spinEntry c s (m-2*b.val) i j| ≤
        J / (W * (1 + 1 / (2*a*d))) *
          Real.exp (-a * (t-(spinEnergy p m b.val+spinSlope p*i)) / W) *
          Real.exp (-a * (w-(spinEnergy q m b.val+spinSlope q*j)) / W)) :
    bandFactor m p q c s t w b J := by
  have h := target_envelope p q c s b ha hd hw hp hq hm
  rwa [div_mul_cancel₀ _ (by positivity)] at h

def bandWindows (m : ℕ) (p q c s t w a J δ κ α γ B : ℝ) (R N : ℕ) : Prop :=
  (∀ b, bandFactor m p q c s (t+R) (w+R) b J) ∧
  (∀ b, bandFactor m p q c s (t-a) (w+R) b δ) ∧
    ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j → ∃ z : ℝ,
      ∀ b, bandFactor m p q c s (t+l) (w+j) b
        (κ * Real.exp (α*((l:ℝ)+j)) * sourceGaussian γ B z b)

theorem band_windows {γ B : ℝ} (hg : 0 < γ) (hB : 1 ≤ B)
    (h : bandWindows m p q c s t w a J δ κ α γ B R N) :
    bandCentral m p q c s t w a J R ∧ bandLow m p q c s t w a δ R ∧
    bandHigh m p q c s t w (4*Real.exp (1/(4*γ))*B) κ α R N := by
  refine ⟨fun b => (target_band_mass p q c s b _ _ _).trans (h.1 b), h.2.1, ?_⟩
  intro l hl j hj hfar
  obtain ⟨z,hz⟩ := h.2.2 l hl j hj hfar
  exact ⟨sourceGaussian γ B z,fun i => source_gaussian_mem z B i hg.le,
    source_gaussian_linear _ z hg hB,fun b =>
      (target_slice_mass p q c s b t (t+N) w (w+N) l j).trans (hz b)⟩

end QuantumCommon
