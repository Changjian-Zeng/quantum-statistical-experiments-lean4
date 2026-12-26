import QuantumCommon.StripSignedFactor
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace QuantumCommon
open Real

variable {c s x y η : ℝ}

theorem strip_square_smooth (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stripSignedSquare c s p.1 p.2) (x,y) := by
  obtain ⟨hx,hx',_⟩ := phase_region_interior hη hp
  have hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => √p.1) (x,y) :=
    contDiffAt_fst.sqrt hx.ne'
  have hg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => √(1-p.1)) (x,y) :=
    (contDiffAt_const.sub contDiffAt_fst).sqrt hx'.ne'
  unfold stripSignedSquare phaseOffset phaseDeficit
  fun_prop

private theorem strip_comp_kernel {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (x,y))
    (he : f (x,y) = 0) : ContDiffAt ℝ 2 (fun p => stripKernel (f p)) (x,y) := by
  have hK : ContDiffAt ℝ 2 stripKernel (f (x,y)) := he.symm ▸ strip_kernel_smooth
  exact hK.comp _ hf

private theorem strip_comp_mul {f : ℝ × ℝ → ℝ} (a : ℝ) (hf : ContDiffAt ℝ 2 f (x,y)) :
    ContDiffAt ℝ 2 (fun p => a*f p) (x,y) :=
  contDiffAt_const.mul hf

theorem strip_factor_smooth (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hη : 0 < η) (hp : (x,y) ∈ phaseRegion c s η)
    (hzero : phaseDeficit c s x y = 0) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stripSignedFactor c s p.1 p.2) (x,y) := by
  obtain ⟨hD,ht,hA,hB,hC,_⟩ := strip_signed_laws hc hs hu hη hp
  have ha := ht.trans_lt hA
  have hb := (mul_nonneg hs.le ht).trans_lt hB
  have hd := (mul_nonneg hc.le ht).trans_lt hC
  have hT := strip_square_smooth hη hp
  have h₀ : stripSignedSquare c s x y = 0 := by rw [stripSignedSquare,hzero,zero_mul]
  have h₁ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stripSignedA c s p.1 p.2) (x,y) := by
    unfold stripSignedA
    fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stripSignedB c s p.1 p.2) (x,y) := by
    unfold stripSignedB stripSignedD stripSignedA
    fun_prop
  have h₃ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stripSignedC c s p.1 p.2) (x,y) := by
    unfold stripSignedC stripSignedD stripSignedA
    fun_prop
  have h₄ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 2*c*s*stripSignedD c s p.1) (x,y) := by
    unfold stripSignedD
    fun_prop
  have hk₁ := strip_comp_kernel (hT.div (h₁.pow 2) (pow_ne_zero _ ha.ne'))
    (by simp only [Pi.div_apply,h₀,zero_div])
  have hk₂ := strip_comp_kernel ((strip_comp_mul (s^2) hT).div (h₂.pow 2) (pow_ne_zero _ hb.ne'))
    (by simp only [Pi.div_apply,h₀,mul_zero,zero_div])
  have hk₃ := strip_comp_kernel ((strip_comp_mul (c^2) hT).div (h₃.pow 2) (pow_ne_zero _ hd.ne'))
    (by simp only [Pi.div_apply,h₀,mul_zero,zero_div])
  exact (((hk₁.div h₁ ha.ne').sub ((strip_comp_mul (s^3) hk₂).div h₂ hb.ne')).add
    ((strip_comp_mul (c^3) hk₃).div h₃ hd.ne')).div h₄
    (show 2*c*s*stripSignedD c s x ≠ 0 by positivity)

end QuantumCommon
