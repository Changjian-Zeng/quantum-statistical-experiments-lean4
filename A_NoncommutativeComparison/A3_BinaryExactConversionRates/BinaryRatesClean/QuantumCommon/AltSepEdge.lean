import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import QuantumCommon.AltSepJoint

noncomputable section
namespace QuantumCommon
open Set Real

/-- A scalar test with the continuous value at the logarithmic parameter. -/
def altEdgeGap (c s : ℝ) : ℝ :=
  (winSlope ((1/4 : ℝ)⁻¹) s + winSlope ((3/4 : ℝ)⁻¹) s) / 2 -
    winSlope ((c * (1/4 : ℝ))⁻¹) s

theorem altEdgeGap_formula {c s : ℝ} (hc : 0 < c) (hs : s ≠ 0) :
    altEdgeGap c s = s⁻¹ * (((1/4 : ℝ)^(-s) + (3/4 : ℝ)^(-s)) / 2 -
      (c * (1/4 : ℝ))^(-s)) := by
  simp only [altEdgeGap, winSlope, ite_eq_right hs, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 1/4),
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/4), Real.inv_rpow (by positivity : 0 ≤ c * (1/4 : ℝ)),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/4), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/4),
    Real.rpow_neg (by positivity : 0 ≤ c * (1/4 : ℝ))]
  ring

theorem altEdgeGap_endpoint {c : ℝ} (hc : 0 < c) : altEdgeGap c (-1) = (c - 2)/4 := by
  rw [altEdgeGap_formula hc (by norm_num)]
  norm_num
  ring

theorem altEdge_log : (Real.log (1/4) + Real.log (3/4)) / 2 < Real.log (1/2) := by
  have h := strictConcaveOn_log_Ioi.2
    (show (1/4:ℝ) ∈ Ioi 0 by norm_num) (show (3/4:ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ) * (1/4) + 1/2 * (3/4) = 1/2 by norm_num] at h
  linarith only [h]

theorem altEdge_negative_power {s : ℝ} (hs : 0 < s) :
    (1/2:ℝ)^(-s) < ((1/4:ℝ)^(-s) + (3/4:ℝ)^(-s)) / 2 := by
  have h := convexOn_exp.2 (mem_univ (Real.log (1/4) * (-s)))
    (mem_univ (Real.log (3/4) * (-s)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hh : Real.log (1/2) * (-s) <
      1/2 * (Real.log (1/4) * (-s)) + 1/2 * (Real.log (3/4) * (-s)) := by
    linarith only [mul_lt_mul_of_neg_right altEdge_log (neg_neg_of_pos hs)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/4),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/4)]
  linarith only [(Real.exp_lt_exp.mpr hh).trans_le h]

/-- Every test except the left endpoint has strict slack at scale two. -/
theorem altEdgeGap_pos {s : ℝ} (hs : -1 < s) : 0 < altEdgeGap 2 s := by
  rcases lt_trichotomy s 0 with hn | rfl | hp
  · rw [altEdgeGap_formula (by norm_num) hn.ne, show (2:ℝ) * (1/4) = 1/2 by norm_num]
    apply mul_pos_of_neg_of_neg (inv_lt_zero.mpr hn)
    apply sub_neg.mpr
    have h := (Real.strictConcaveOn_rpow (neg_pos.mpr hn) (by linarith only [hs])).2
      (show (1/4:ℝ) ∈ Ici 0 by norm_num) (show (3/4:ℝ) ∈ Ici 0 by norm_num)
      (by norm_num) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1/2:ℝ) * (1/4) + 1/2 * (3/4) = 1/2 by norm_num] at h
    linarith only [h]
  · simp only [altEdgeGap, winSlope, ite_true, Real.log_inv,
      show (2:ℝ) * (1/4) = 1/2 by norm_num]
    linarith only [altEdge_log]
  · rw [altEdgeGap_formula (by norm_num) hp.ne', show (2:ℝ) * (1/4) = 1/2 by norm_num]
    exact mul_pos (inv_pos.mpr hp) (sub_pos.mpr (altEdge_negative_power hp))

end QuantumCommon
