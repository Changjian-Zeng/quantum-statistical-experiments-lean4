import QuantumCommon.DriftTwice

noncomputable section
namespace QuantumCommon

variable {p r V : ℝ}

theorem drift_cut (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hr' : r < 1/2)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (V,V,r)) :
    ContDiffAt ℝ 2 (fun X : ℝ × ℝ × ℝ => arcCut p X.2.2 (g X)) (V,V,r) := by
  have h₁ := spin_slope_pos hp hp'
  have h₂ : 0 < 1-p := by linarith
  have h₃ : 0 < 1-r := by linarith
  have h₄ : 0 < 1-2*r := by linarith
  unfold arcCut spinDiv
  fun_prop (disch := dsimp; positivity)

end QuantumCommon
