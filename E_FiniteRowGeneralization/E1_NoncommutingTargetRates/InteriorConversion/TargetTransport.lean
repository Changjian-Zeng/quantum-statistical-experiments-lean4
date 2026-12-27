import SourceRates
import CommonTarget
import AnchorGain

/-! Postprocessing preserves near-target slopes. Reversible compression
extends the source mixture formula to targets on a common support. -/

namespace QuantumCommon
open QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped ENNReal

variable {ι I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] {X : ι → Sq I} {Y : ι → Sq J} {B : ι → Sq D}
    {r : ℝ} {τ : Sq I}

def NearSlope (X : ι → Sq I) (Y : ι → Sq J) (r : ℝ) : Prop :=
  ∃ᶠ Z in 𝓝 Y, (∀ i, IsQuantumState (Z i)) ∧ ∃ z ∈ blockSlopes (plainBlocks X Z), r < z

theorem near_slope_push (h : NearSlope X Y r) (e : Exact Y B) : NearSlope X B r := by
  obtain ⟨Φ,hΦ⟩ := e
  let f (Z : ι → Sq J) (i : ι) := Φ.apply (Z i)
  have hc : Continuous f := continuous_pi fun i =>
    Φ.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply i)
  have ht : Tendsto f (𝓝 Y) (𝓝 B) := by
    rw [← show f Y = B from funext hΦ]
    exact hc.tendsto _
  apply ht.frequently
  apply h.mono
  rintro Z ⟨hz,z,⟨n,m,hn,g,eq⟩,lt⟩
  have step : Exact Z (f Z) := ⟨Φ,fun _ => rfl⟩
  exact ⟨fun i => Φ.apply_isQuantumState (hz i),z,
    ⟨n,m,hn,exact_trans g (exact_power step m),eq⟩,lt⟩

theorem mixed_common_source_rate [Fintype ι] [Nonempty ι]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (sy : SameRange Y) (hτ : IsFaithfulState τ) :
    asymptoticRateOf (plainBlocks X Y) =
      ⨆ t : Set.Ioo (0:ℝ) 1, asymptoticRateOf (plainBlocks (mixedRows X τ t) Y) := by
  obtain ⟨d,Z,hz,yz,zy,hd,_⟩ := row_support_dimension hy sy
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have transport (A : ι → Sq I) : plainBlocks A Y = plainBlocks A Z :=
    mean_plain_rebase (exact_id A) (exact_id A) yz zy
  rw [transport X, mixed_source_rate hx hz hτ]
  apply iSup_congr
  intro t
  rw [transport (mixedRows X τ t)]

end QuantumCommon
