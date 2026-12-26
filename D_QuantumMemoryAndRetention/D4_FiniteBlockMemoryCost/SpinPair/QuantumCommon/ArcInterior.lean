import QuantumCommon.ArcCutBound

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_cut_inside {s t d : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hr : 0 < r) (hr' : r < 1/2)
    (hz : 0 < z) (hz' : 1/2-r ≤ 1-2*z)
    (hd : 0 ≤ d) (ht : |t-arcEnergy p r u| ≤ 4*d)
    (hw : d+|z-r| < min (u^2) (s^2-u^2) / arcFactor p r u) :
    0 < arcCut p z t ∧ arcCut p z t < s^2 := by
  have hf := arc_factor_pos hp hp' hr hr' u
  have hh := arc_cut_bound hp hp' hr hr' hz hz' hd ht
  rw [lt_div_iff₀ hf, mul_comm] at hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hh.trans_lt hw)
  constructor
  · linarith only [(abs_lt.mp h₁).1]
  · linarith only [(abs_lt.mp h₂).2]

def arcRegion (p r u s : ℝ) := min (u^2) (s^2-u^2) / arcFactor p r u

theorem arc_region_pos (hp : 0 < p) (hp' : p < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (hu : 0 < u) (hu' : u < s) :
    0 < arcRegion p r u s :=
  div_pos (lt_min (sq_pos_of_pos hu) (by nlinarith)) (arc_factor_pos hp hp' hr hr' u)

theorem arc_region_pair (hp : 0 < p) (hp' : p < 1/2)
    (hq : 0 < q) (hq' : q < 1/2) (hc : 0 < c) (hs : 0 < s)
    (h : arcTie p q c s u v ℓ a b r) :
    0 < min (arcRegion p r u s) (arcRegion q r (s*v-c*u) s) := by
  obtain ⟨hu,hu',hv,he,hw,_,_,_,hr,hr',_⟩ := h
  have hv' : v ≤ 1 := by nlinarith
  have hw' : s*v-c*u < s := by nlinarith
  exact lt_min (arc_region_pos hp hp' hr hr' hu hu')
    (arc_region_pos hq hq' hr hr' hw hw')

end QuantumCommon
