import QuantumCommon.CalibState

/-! Calibration of a common report mechanism and a fixed fallback experiment. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Filter Topology
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

/-- The correction works simultaneously on all hypotheses. No target row
is required to be faithful. The reports themselves must respect support inclusion. -/
theorem eventual_calibration {Y F : τ → Matrix ι ι ℂ}
    (hy : ∀ i, IsQuantumState (Y i)) (hf : ∀ i, IsQuantumState (F i))
    (hs : ∀ i, LinearMap.range (F i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    {P : ℕ → Matrix τ τ ℝ} {f : ℕ → τ → ℝ}
    (hp : Tendsto P atTop (𝓝 1)) (h0 : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0))
    (hw : ∀ n i, (∑ t, P n i t) + f n i = 1)
    (hm : ∀ n i j, P n i j ≠ 0 →
      LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) :
    ∀ᶠ n in atTop, ∃ B : τ → Matrix ι ι ℂ, (∀ i, IsQuantumState (B i)) ∧
      (∀ i, LinearMap.range (B i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      ∀ i, (∑ j, (P n i j : ℂ) • B j) + (f n i : ℂ) • F i = Y i := by
  have hi : ∀ᶠ n in atTop, ∀ i j, (P n)⁻¹ i j ≠ 0 →
      LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
    filter_upwards [calib_report_unit hp] with n hn
    exact calib_inverse_pattern
      (fun i j => LinearMap.range (Y j).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
      (fun _ => le_rfl) (fun _ _ _ h1 h2 => h2.trans h1) (P n) hn (hm n)
  filter_upwards [calib_report_unit hp,hi,calibration_psd hy hf hs hp h0 hi]
    with n hu hin hpos
  exact ⟨calibratedRows Y F (P n) (f n),
    fun i => ⟨hpos i, calibration_trace (P n) (f n) hy hf hu (hw n) i⟩,
    calibration_range (P n) (f n) hs hin, calibration_identity Y F (P n) (f n) hu⟩

end QuantumCommon
