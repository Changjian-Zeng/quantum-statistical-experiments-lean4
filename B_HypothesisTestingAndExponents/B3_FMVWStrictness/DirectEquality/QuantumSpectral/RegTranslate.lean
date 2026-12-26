import QuantumSpectral.RegCongEnds
import QuantumSpectral.RegPin

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


variable {M : Space d} {n : ℕ} {h : ℝ}


theorem reg_dom_pd (px : X.PosDef) (py : Y.PosDef) (pm : M.PosSemidef)
    (hh : h ∈ Icc (0:ℝ) 1) (k : ∀ n (f : Space d → ℝ), Trial d n f →
      f M ≤ f X ^ (1-h) * f Y ^ h) : M ≤ relativeArc X Y h :=
  reg_trial_return px pm (reg_pin (reg_pd_tilt px py) (tilt_psd px.posSemidef pm 1) hh
    (reg_trial_transfer px k))

theorem reg_dom_left (px : X.PosDef) (py : Y.PosSemidef) (pm : M.PosSemidef)
    (hh : 0 < h) (k : ∀ n (f : Space d → ℝ), Trial d n f →
      f M ≤ f X ^ (1-h) * f Y ^ h) : M ≤ relativeArc X Y h :=
  reg_trial_return px pm (reg_pin_pos (tilt_psd px.posSemidef py 1)
    (tilt_psd px.posSemidef pm 1) hh (reg_trial_transfer px k))

end QuantumSpectral
#print axioms QuantumSpectral.reg_dom_pd
#print axioms QuantumSpectral.reg_dom_left

