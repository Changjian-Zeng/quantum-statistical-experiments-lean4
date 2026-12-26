import QuantumCommon.AltSepEdgePair
import QuantumCommon.AltCritical

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

set_option maxHeartbeats 850000

theorem altEdgeTarget_state (i : Fin 2) : IsQuantumState (altPinPair (1/4) i) :=
  altPinPair_state (by norm_num) (by norm_num) i

theorem altEdge_path_ne {c s : ℝ} (hc : 0 < c) (hs : s ≠ 0)
    (Ψ : CPTPMap altEdgeSource.W altEdgeTarget.W) :
    altPath altEdgeSource altEdgeTarget c s (choiOnPairs Ψ.toLinearMap) =
      altEdgeGap c s • (1 : Sq altEdgeSource.W) := by
  have h (a : ℝ) : meanDualApply Ψ (a • (1 : Sq altEdgeTarget.W)) =
      a • (1 : Sq altEdgeSource.W) := by
    simp only [meanDualApply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Finset.smul_sum, Ψ.trace_preserving]
  have hu : altEdgeSource.columnᴴ * mpow (altEdgePair 0) (-s) * altEdgeSource.column =
      (((1/4 : ℝ)^(-s) + (3/4 : ℝ)^(-s)) / 2) • (1 : Sq altEdgeSource.W) :=
    altEdgeSource_power _
  have hv : altEdgeTarget.columnᴴ * mpow (altPinPair (1/4) 0) (-s) * altEdgeTarget.column =
      ((1/4 : ℝ)^(-s)) • (1 : Sq altEdgeTarget.W) := altEdgeTarget_power _
  rw [altPath_eq (altEdgePair_state 0).1 (altEdgeTarget_state 0).1 _ _ hc hs Ψ,
    hu, hv, h, smul_smul, ← Real.mul_rpow hc.le (by norm_num : (0:ℝ) ≤ 1/4), ← sub_smul,
    smul_smul, altEdgeGap_formula hc hs]

/-- The same scalar formula holds on the logarithmic extension at zero. -/
theorem altEdge_path {c : ℝ} (hc : 0 < c) (s : ℝ)
    (Ψ : CPTPMap altEdgeSource.W altEdgeTarget.W) :
    altPath altEdgeSource altEdgeTarget c s (choiOnPairs Ψ.toLinearMap) =
      altEdgeGap c s • (1 : Sq altEdgeSource.W) := by
  by_cases hs : s = 0
  · subst s
    have hgap : Continuous (altEdgeGap c) :=
      (((winSlope_cont (by norm_num : 0 < (1/4:ℝ)⁻¹)).add
        (winSlope_cont (by norm_num : 0 < (3/4:ℝ)⁻¹))).div_const 2).sub
          (winSlope_cont (by positivity : 0 < (c * (1/4 : ℝ))⁻¹))
    have h := isClosed_eq (altPath_continuous altEdgeSource altEdgeTarget hc
      (choiOnPairs Ψ.toLinearMap)) (hgap.smul (continuous_const (y := (1 : Sq altEdgeSource.W))))
    have he := h.closure_subset_iff.mpr
      (show Ioc (0:ℝ) 1 ⊆ _ from fun _ ht => altEdge_path_ne hc ht.1.ne' Ψ)
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)] at he
    exact he (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  exact altEdge_path_ne hc hs Ψ

theorem altEdge_path_psd {c s : ℝ} (hc : 0 < c)
    (Ψ : CPTPMap altEdgeSource.W altEdgeTarget.W) :
    (altPath altEdgeSource altEdgeTarget c s (choiOnPairs Ψ.toLinearMap)).PosSemidef ↔
      0 ≤ altEdgeGap c s := by
  rw [altEdge_path hc s Ψ]
  refine ⟨fun e => ?_, fun h => PosSemidef.one.smul h⟩
  obtain ⟨i⟩ := altEdgeSource.nw
  have hd := (Complex.nonneg_iff.mp (e.diag_nonneg (i := i))).1
  simpa [Complex.real_smul] using hd

theorem altEdge_at_two : AltLevel altEdgeSource altEdgeTarget 2 0 altEdgeChoi := by
  refine ⟨altEdgeChoi_mem, fun s => ?_⟩
  rw [zero_smul, sub_zero]
  apply (altEdge_path_psd (s := s.val) (by norm_num : (0:ℝ) < 2) altEdgeChannel).mpr
  rcases s.property.1.eq_or_lt with he | he
  · rw [← he, altEdgeGap_endpoint (by norm_num)]
    norm_num
  exact (altEdgeGap_pos he).le

/-- The exact threshold is two and is attained by the identity channel. -/
theorem altEdge_threshold (c : ℝ) :
    (∃ Ψ, WinMeets altEdgeSource altEdgeTarget Ψ c) ↔ 2 ≤ c := by
  constructor
  · rintro ⟨Ψ,h⟩
    have hc := h.2.1
    have hC := (altLevel_channel (altEdgePair_state 0).1 (altEdgeTarget_state 0).1
      _ _ hc Ψ).mpr h
    have h₁ := hC.2 ⟨-1, by constructor <;> norm_num⟩
    rw [zero_smul, sub_zero] at h₁
    have hp := zero_lt_one.trans_le hc
    have h₂ := (altEdge_path_psd (s := -1) hp Ψ).mp h₁
    rw [altEdgeGap_endpoint hp] at h₂
    linarith only [h₂]
  · intro hc
    refine ⟨altEdgeChannel, (altLevel_channel (altEdgePair_state 0).1
      (altEdgeTarget_state 0).1 _ _ (by linarith : 1 ≤ c) altEdgeChannel).mp ?_⟩
    exact altLevel_mono (by norm_num : (0:ℝ) < 2) hc altEdge_at_two

end QuantumCommon
