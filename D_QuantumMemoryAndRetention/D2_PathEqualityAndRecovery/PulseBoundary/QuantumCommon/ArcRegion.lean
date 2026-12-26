import QuantumCommon.ArcQuadratic
import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}


theorem arc_cut_half {t d : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (hz : 0 < z) (hz' : 1/2-r ≤ 1-2*z)
    (hd : 0 ≤ d) (ht : |t-arcEnergy p r u| ≤ 4*d)
    (hw : 2*(d+|z-r|) < arcRegion p r u s) :
    u^2/2 ≤ arcCut p z t := by
  have hf := arc_factor_pos hp hp' hr hr' u
  have hh := arc_cut_bound hp hp' hr hr' hz hz' hd ht
  unfold arcRegion at hw
  rw [lt_div_iff₀ hf] at hw
  linarith only [(lt_min_iff.mp hw).1, (abs_le.mp hh).1]

def arcDepth (c s u v : ℝ) := min (c^2) (min (u^2/2) ((s*v-c*u)^2/2)) / 2

theorem arc_depth_pos (hc : 0 < c) (hu : 0 < u) (hw : 0 < s*v-c*u) :
    0 < arcDepth c s u v := by unfold arcDepth; positivity

set_option maxHeartbeats 1200000 in
theorem arc_in_region {t f d : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) (hd : 0 < d)
    (hw : 2*(d+|z-r|) < arcRange p q c s u v r)
    (ht : d/4 ≤ bandLevel p q s a b r ℓ-t) (ht' : bandLevel p q s a b r ℓ-t ≤ 4*d)
    (hf : d/4 ≤ bandLevel p q s a b r ℓ-f) (hf' : bandLevel p q s a b r ℓ-f ≤ 4*d) :
    (arcCut p z t,arcCut q z f) ∈ phaseRegion c s (2*arcDepth c s u v) ∧
    (a+b)/4*(d+(z-r)^2) ≤ phaseDeficit c s (arcCut p z t) (arcCut q z f) ∧
    phaseDeficit c s (arcCut p z t) (arcCut q z f) ≤ arcUpper p r u v a b*(d+(z-r)^2) := by
  have hrw := (arc_quadratic hp hp' hq hq' hc hs huv h).2.2.2 d z t f hd.le
    (by linarith [abs_nonneg (z-r)]) ht ht' hf hf'
  obtain ⟨hz,_,hi,hi',_,hj',hl,hh⟩ := hrw
  obtain ⟨he,he',_⟩ := arc_level hp hp' hq hq' h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h
  unfold arcRange at hw
  simp only [lt_min_iff] at hw
  obtain ⟨_,_,hg,h₁,h₂⟩ := hw
  have hz' : 1/2-r ≤ 1-2*z := by linarith [le_abs_self (z-r)]
  have hp₁ := arc_cut_half hp hp' hr hr' hz hz' hd.le
    (show |t-arcEnergy p r u| ≤ 4*d by rw [he]; exact abs_le.mpr ⟨by linarith,by linarith⟩) h₁
  have hq₁ := arc_cut_half hq hq' hr hr' hz hz' hd.le
    (show |f-arcEnergy q r (s*v-c*u)| ≤ 4*d by rw [he']; exact abs_le.mpr ⟨by linarith,by linarith⟩) h₂
  have hdep : 2*arcDepth c s u v ≤ min (c^2) (min (u^2/2) ((s*v-c*u)^2/2)) := by
    unfold arcDepth; linarith
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hdep
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  refine ⟨⟨⟨⟨⟨h₅.trans hp₁,?_⟩,⟨h₆.trans hq₁,?_⟩⟩,?_⟩,?_⟩,hl,hh⟩
  · change arcCut p z t ≤ _; linarith
  · change arcCut q z f ≤ _; linarith
  · change c*√(arcCut p z t) ≤ s*√(1-arcCut p z t)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hi.le,sq_sqrt (by nlinarith : 0 ≤ 1-arcCut p z t)]
    nlinarith [congrArg (fun y => y*arcCut p z t) huv]
  · exact le_trans (show 0 ≤ (a+b)/4*(d+(z-r)^2) by positivity) hl

end QuantumCommon
