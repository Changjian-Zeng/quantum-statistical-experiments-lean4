import QuantumSpectral.MeetGap
import QuantumSpectral.MeetCapLower
import QuantumSpectral.MeetCapStrict

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


variable {t r h : ℝ} {T : Set (Space 4)}

theorem short_rate_radial (ht : Positive.PositiveFamily T) (p : 0 < t) (r : ℝ) :
    t • shortJ ∈ bareRegion (augmentedTests T r) ↔ t ≤ Real.exp (strongRate {shortRho} T r) / 2 := by
  have pos : 0 < t*2 := by positivity
  have e : Real.exp (Real.log (t*2)) • shortRho = t • shortJ := by
    rw [Real.exp_log pos,shortRho,smul_smul,show t*2*(1/2) = t by ring]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),← Real.log_le_iff_le_exp pos,
    (Positive.strong_power shortRho_flat ht r _).1,e]
  exact ⟨fun b => b.2,fun b => ⟨shortJ_psd.smul p.le,b⟩⟩

theorem short_below (r : ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
    shortCap r h ≤ Real.exp (shortNew r) / 2 := by
  rw [short_new]
  exact (short_rate_radial (meet_positive shortP_flat.1 shortQ_flat.1) (short_cap_pos r h) r).mp
    (short_lower r hh)

theorem short_floor (r : ℝ) :
    max (shortCap r 0) (shortCap r 1) ≤ Real.exp (shortOld r) / 2 := by
  have ht : Positive.PositiveFamily {shortP} := ⟨by simpa using shortP_flat.1,isCompact_singleton⟩
  rw [short_old]
  apply le_trans _ (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (le_max_left _ _))
    (by norm_num : (0:ℝ) ≤ 2))
  apply max_le
  · rw [← short_rate_radial ht (short_cap_pos _ _) r,short_cap_zero,augmentedTests,image_singleton]
    exact single_flat_member (shortP_flat.1.smul (Real.exp_pos r).le) shortRho_flat.1
      (by change shortRho.trace.re ≤ 1; rw [shortRho_flat.2,Complex.one_re])
  · rw [← short_rate_radial ht (short_cap_pos _ _) r,short_cap_one,← smul_smul,
      augmentedTests,image_singleton]
    change Real.exp r • shortCommon ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortP})
    rw [single_dom_iff (shortP_flat.1.smul (Real.exp_pos r).le)
      (shortCommon_psd.smul (Real.exp_pos r).le)]
    refine Or.inr (Or.inl ?_)
    rw [Matrix.le_iff,← smul_sub]
    exact (Matrix.le_iff.mp shortCommon_leP).smul (Real.exp_pos _).le

theorem short_strict
    (hh : ∃ z ∈ Ioo (0:ℝ) 1, max (shortCap r 0) (shortCap r 1) < shortCap r z) :
    shortOld r < shortNew r := by
  apply Real.exp_lt_exp.mp
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
  rcases short_beaten r with l|⟨h,hi,t⟩
  · obtain ⟨z,hz,m⟩ := hh
    exact (l.trans_lt m).trans_le (short_below r ⟨hz.1.le,hz.2.le⟩)
  · exact t.trans_le (short_below r ⟨hi.1.le,hi.2.le⟩)

theorem short_strict_example : shortOld shortR < shortNew shortR := by
  refine short_strict ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  rw [short_cap_zero,short_cap_one,show Real.exp shortR = 33/16 by
    rw [shortR,Real.exp_log (by norm_num)],shortCap,sub_self,mul_zero,Real.exp_zero,one_mul]
  rw [show (33/16 : ℝ)*(8/33)=1/2 by norm_num,max_self]
  have t := shortX_gt (h := 1/2) (by norm_num) (by norm_num)
  rw [Real.lt_sqrt (by norm_num)]
  linarith

end QuantumSpectral

#print axioms QuantumSpectral.short_rate_radial
#print axioms QuantumSpectral.short_below
#print axioms QuantumSpectral.short_floor
#print axioms QuantumSpectral.short_strict
#print axioms QuantumSpectral.short_strict_example
