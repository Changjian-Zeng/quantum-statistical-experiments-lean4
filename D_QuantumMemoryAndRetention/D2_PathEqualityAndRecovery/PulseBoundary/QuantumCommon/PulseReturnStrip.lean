import QuantumCommon.PulseStrip
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}

theorem pulse_rotation_analytic (H : PulseSpace ι κ) (s : ℝ) :
    AnalyticAt ℝ (pulseRotation H) s := by
  have he : pulseRotation H = fun t : ℝ => exp (t • ((Complex.I/2) • H)) := by
    funext t
    rw [pulseRotation,← smul_assoc,Complex.real_smul,mul_div_assoc]
  rw [he]
  have ha : AnalyticAt ℝ (fun t : ℝ => t • ((Complex.I/2) • H)) s :=
    analyticAt_id.smul analyticAt_const
  exact (exp_analytic (𝕂 := ℝ) _).comp ha

theorem pulse_strip_samples (h : PulseStrip H L Ω F X Y) :
    AnalyticOnNhd ℝ (fun t => (X t,Y t)) Set.univ := by
  intro t ht
  have he : (fun s => (X s,Y s)) =
      fun s => pulseRotation H s * F (s*Complex.I) * pulseRotation (-L) s := funext h.samples
  rw [he]
  exact ((pulse_rotation_analytic H t).mul (pulse_strip_analytic h t ht)).mul
    (pulse_rotation_analytic (-L) t)

theorem pulse_strip_tangent (h : PulseStrip H L Ω F X Y)
    (dF : HasDerivAt F ((2:ℂ)⁻¹ • (L-H)) 0) :
    HasDerivAt (fun t => (X t,Y t)) 0 0 := by
  have he : HasDerivAt (fun t : ℝ => (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I
  have hw : HasDerivAt (fun t : ℝ => F ((t:ℂ)*Complex.I)) ((Complex.I/2) • (L-H)) 0 := by
    simpa only [Function.comp_def,smul_smul,div_eq_mul_inv] using
      dF.scomp_of_eq (0:ℝ) he (by simp)
  have hd := ((pulse_rotation_deriv H).mul hw).mul (pulse_rotation_deriv (-L))
  simp only [Pi.mul_apply,pulse_rotation_zero,Complex.ofReal_zero,zero_mul,h.origin,
    mul_one,one_mul,← smul_add,add_sub_cancel,add_neg_cancel,smul_zero] at hd
  have hf : (fun s => (X s,Y s)) =
      fun s => pulseRotation H s * F (s*Complex.I) * pulseRotation (-L) s := funext h.samples
  rw [hf]
  exact hd

end QuantumCommon
