import QuantumCommon.OrderNonorth
import QuantumCommon.EdgeWalkPeak
import QuantumCommon.WalkShift
import QuantumCommon.MaskWalk

/-! A common support suffices for a positive peak without any trace
normalization. The rescaling is applied only to the scalar walk. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {J : Type} [Fintype J] [DecidableEq J] {R V : Sq J}

theorem short_walk_peak (hr : R.PosSemidef) (hv : V.PosSemidef) (hn : R ≠ 0)
    (hs : supportedIn R V) :
    ∃ z : ℤ, 0 < walkMass R V z ∧ ∀ k, walkMass R V k ≤ walkMass R V z := by
  have hw : ∃ w, w ≠ 0 ∧ w ∈ LinearMap.range R.mulVecLin := by
    by_contra! hz
    apply hn
    ext i j
    have e : R *ᵥ Pi.single j 1 = 0 :=
      by_contra fun h => hz _ h ⟨_,rfl⟩
    rw [mulVec_single_one] at e
    exact congrFun e i
  obtain ⟨w,hw,hw'⟩ := hw
  obtain ⟨c,hc,he⟩ := (positive_common_iff hr hv).mpr
    ⟨w,hw,hw',domain_range hr hv hs hw'⟩
  have hp : 0 < walkMass R V 0 := by
    simpa [walkMass] using hc.trans_le (le_csSup ⟨_,subtrace_le⟩ he)
  let d := max R.trace.re V.trace.re
  have hd : 0 < d := (domain_trace_pos hr hn).trans_le (le_max_left _ _)
  have hb (j : ℤ) : walkMass R V j/d ≤ min ((2:ℝ)^j) ((2:ℝ)^(-j)) := by
    have h₁ := hr.smul (show (0:ℂ) ≤ (((2:ℝ)^j):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ 2^j by positivity))
    have h₂ := hv.smul (show (0:ℂ) ≤ (((2:ℝ)^(-j)):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ 2^(-j) by positivity))
    have h := (common_trace_max h₁ h₂).1
    have ha := subtrace_le h
    rw [common_swap] at h
    have hb := subtrace_le h
    simp only [trace_smul,smul_eq_mul,← Complex.ofReal_zpow,Complex.re_ofReal_mul] at ha hb
    rw [common_swap] at hb
    unfold walkMass
    simp only [← Complex.ofReal_zpow]
    exact le_min ((div_le_iff₀ hd).mpr (ha.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
      ((div_le_iff₀ hd).mpr (hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (by positivity))))
  obtain ⟨z,hz,_⟩ := edge_rightmost (fun j => walkMass R V j/d) (div_pos hp hd) hb
  have hg (j : ℤ) := (div_le_div_iff_of_pos_right hd).mp (hz j)
  exact ⟨z,hp.trans_le (hg 0),hg⟩

end QuantumCommon
