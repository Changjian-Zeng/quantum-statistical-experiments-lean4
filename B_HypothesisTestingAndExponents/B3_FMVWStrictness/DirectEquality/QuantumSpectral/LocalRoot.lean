import QuantumSpectral.CharacterQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace QuantumSpectral.Interpolation
open Filter
open scoped Classical Topology

variable (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem quad_local :
    ∃ g : A → A, g 0 = 0 ∧ ∀ᶠ y in 𝓝 (0:A),
      DifferentiableAt ℂ g y ∧ g y + g y * g y = y ∧ ‖g y‖ < 1 := by
  let f : A → A := fun x => x + x*x
  let i := ContinuousLinearEquiv.refl ℂ A
  have h : HasStrictFDerivAt f (i : A →L[ℂ] A) 0 := by
    have h0 := hasStrictFDerivAt_id (𝕜:=ℂ) (0:A)
    have hk : HasStrictFDerivAt f _ (0:A) := h0.add (h0.mul h0)
    simpa [i] using hk
  have ha : AnalyticAt ℂ f 0 := by
    exact analyticAt_id.add (analyticAt_id.mul analyticAt_id)
  let H := h.toOpenPartialHomeomorph f
  have hinv : AnalyticAt ℂ H.symm (0:A) := by
    have h1 : AnalyticAt ℂ H.symm (f 0) :=
      H.analyticAt_symm' (i:=i) h.mem_toOpenPartialHomeomorph_source ha h.hasFDerivAt.fderiv
    simpa [f] using h1
  have hzero : H.symm (0:A) = 0 := by
    have h1 : H.symm (f 0) = 0 := h.localInverse_apply_image
    simpa [f] using h1
  have hs : ∀ᶠ y in 𝓝 (0:A), ‖H.symm y‖ < 1 :=
    hinv.continuousAt.norm.eventually (gt_mem_nhds (by simp [hzero]))
  have hr : ∀ᶠ y in 𝓝 (0:A), f (H.symm y) = y := by
    have h1 : ∀ᶠ y in 𝓝 (f 0), f (H.symm y) = y := h.eventually_right_inverse
    simpa [f] using h1
  refine ⟨H.symm, hzero, ?_⟩
  filter_upwards [hinv.eventually_analyticAt,hr,hs] with y hd hy hs'
  exact ⟨hd.differentiableAt,hy,hs'⟩

theorem root_small :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : A, ‖x - 1‖ < δ → ∃ y : A, y*y = x ∧ ‖y - 1‖ < 1 := by
  obtain ⟨g,hg,H⟩ := quad_local A
  let z := algebraMap ℂ A ((4:ℂ)⁻¹)
  have hz : (4:A)*z = 1 := by
    change 4 * algebraMap ℂ A ((4:ℂ)⁻¹) = 1
    have he := congrArg (algebraMap ℂ A) (mul_inv_cancel₀ (show (4:ℂ) ≠ 0 by norm_num))
    simpa only [map_mul, map_ofNat, map_one] using he
  let f : A → A := fun x => (x-1)*z
  have hf : Tendsto f (𝓝 1) (𝓝 0) := by
    have hc : ContinuousAt f (1:A) := by unfold f; fun_prop
    simpa only [f, sub_self, zero_mul] using hc.tendsto
  have h0 : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg] using H.self_of_nhds.1.continuousAt.tendsto
  have h1 : Tendsto (fun x => (1:A) + 2*g (f x) - 1) (𝓝 1) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:A))).add
      ((tendsto_const_nhds (x:=(2:A))).mul (h0.comp hf))).sub (tendsto_const_nhds (x:=(1:A)))
  have h2 : ∀ᶠ x in 𝓝 (1:A), ∃ y : A, y*y = x ∧ ‖y - 1‖ < 1 := by
    filter_upwards [hf.eventually H, h1.norm.eventually (gt_mem_nhds (show ‖(0:A)‖ < 1 by simp))] with x hx hb
    refine ⟨1+2*g (f x),?_,hb⟩
    have e : g (f x) + g (f x) * g (f x) = (x - 1)*z := hx.2.1
    linear_combination 4*e+(x-1)*hz
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h2
  exact ⟨δ,hδ,fun x hx => hsub (show x ∈ Metric.ball (1:A) δ by
    rwa [Metric.mem_ball, dist_eq_norm])⟩

end QuantumSpectral.Interpolation
