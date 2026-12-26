import QuantumCommon.MassLaw
import QuantumCommon.SharpMass
import QuantumCommon.ApproxMass
import QuantumCommon.ChoiSDP

namespace QuantumCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open QCert Matrix Filter
open scoped ComplexOrder

theorem fixed_mass_law : MassLaw ((255:ℝ)/256*(361/362)) (1241/10000) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, sharp_right_trace⟩
  intro n
  refine ⟨tpow sharpM n,tpow_psd sharpM_psd n,tpow_mono sharpM_psd sharp_leftR_ge n,
    tpow_mono sharpM_psd sharp_leftS_ge n,?_⟩
  rw [tpow_trace_re sharpM_psd,sharpM_trace,div_one]

theorem fixed_strict_gap : StrictGap 312 :=
  strict_gap_of_power fixed_mass_law (by decide) sharp_power

theorem original_decay_strict :
    limsup (QRate.best (imperfect (fun n => Real.exp (-decay*n)))) atTop < 1 / 312 := by
  apply fixed_strict_gap.2.2.2.2
  have hd := decay_pos
  norm_num
  linarith

end QuantumCommon
