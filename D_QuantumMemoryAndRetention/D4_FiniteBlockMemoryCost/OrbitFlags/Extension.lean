import Leakage
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace LieMemory
open Metric Module Set Filter Topology MeasureTheory
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x₀ : E} {g : ℝ → E → F}

def increment (g : ℝ → E → F) (t : ℝ) (x : E) :=
  if t = 0 then deriv (fun u => g u x) 0 else t⁻¹ • (g t x - g 0 x)

omit [CompleteSpace F] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem moving_increment (σ : F) (init : ∀ x, g 0 x = σ) :
    movingPoint σ (increment g) = g := by
  funext t x
  by_cases ht : t = 0
  · subst t
    simp [movingPoint,init]
  simp [movingPoint,increment,ht,smul_inv_smul₀,init]

omit [CompleteSpace F] in
theorem smooth_box (hg : ContDiffAt ℝ 2 g.uncurry (0,x₀)) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 2 g.uncurry (ball (0 : ℝ) r ×ˢ ball x₀ r) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by simp))
  refine ⟨r,hr,?_⟩
  rw [ball_prod_same]
  exact fun _ hx => (h hx).contDiffWithinAt

omit [CompleteSpace F] in
theorem scaled_into {t r s : ℝ} (ht : t ∈ ball (0 : ℝ) r) (hs : s ∈ uIcc (0 : ℝ) 1) :
    s*t ∈ ball (0 : ℝ) r := by
  rw [uIcc_of_le zero_le_one] at hs
  rw [mem_ball,Real.dist_eq,sub_zero] at ht ⊢
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt ht

def averageSlope (g : ℝ → E → F) (z : ℝ × E) (s : ℝ) :=
  deriv (fun u => g u z.2) (s*z.1)

omit [CompleteSpace F] in
theorem slope_smooth {r : ℝ}
    (hg : ContDiffOn ℝ 2 g.uncurry (ball (0 : ℝ) r ×ˢ ball x₀ r)) :
    ContDiffOn ℝ 1 (averageSlope g).uncurry
      ((ball (0 : ℝ) r ×ˢ ball x₀ r) ×ˢ uIcc (0 : ℝ) 1) := by
  let h : (ℝ × E) × ℝ → ℝ × E := fun z => (z.2*z.1.1,z.1.2)
  have hc : ContDiff ℝ 1 h := by unfold h; fun_prop
  have a := (hg.fderiv_left (n := 1) isOpen_ball).clm_apply
    (contDiffOn_const (c := (1 : ℝ)))
  exact a.comp hc.contDiffOn (fun _ hz => ⟨scaled_into hz.1.1 hz.2,hz.1.2⟩)

set_option maxHeartbeats 750000 in
theorem increment_integral {r : ℝ}
    (hg : ContDiffOn ℝ 2 g.uncurry (ball (0 : ℝ) r ×ˢ ball x₀ r))
    (z : ℝ × E) (hz : z ∈ ball (0 : ℝ) r ×ˢ ball x₀ r) :
    increment g z.1 z.2 = ∫ s in (0 : ℝ)..1, averageSlope g z s := by
  rcases z with ⟨t,x⟩
  by_cases ht : t = 0
  · subst t
    simp [increment,averageSlope,intervalIntegral.integral_const]
  have cont : ContinuousOn (averageSlope g (t,x)) (uIcc (0 : ℝ) 1) :=
    (slope_smooth hg).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hz,hs⟩)
  have chain (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => g (s*t) x) (t • averageSlope g (t,x) s) s := by
    have h : ContDiffAt ℝ 2 g.uncurry (s*t,x) := hg.contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨scaled_into hz.1 hs,hz.2⟩)
    have part : DifferentiableAt ℝ (fun u => g u x) (s*t) :=
      (h.differentiableAt (by decide)).comp (f := fun u : ℝ => (u,x)) (s*t) (differentiableAt_id.prodMk
        (differentiableAt_const x))
    have a : HasDerivAt (fun u : ℝ => u*t) t s := by
      simpa using (hasDerivAt_id' s).mul_const t
    exact part.hasDerivAt.scomp s a
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt chain
    ((continuousOn_const.smul cont).intervalIntegrable)
  rw [intervalIntegral.integral_smul,one_mul,zero_mul] at eq
  change increment g t x = _
  simp only [increment,ht,ite_false,← eq,inv_smul_smul₀ ht]

theorem increment_smooth (hg : ContDiffAt ℝ 2 g.uncurry (0,x₀)) :
    ContDiffAt ℝ 1 (increment g).uncurry (0,x₀) := by
  obtain ⟨r,hr,h⟩ := smooth_box hg
  have eq := (slope_smooth h).parametric_intervalIntegral
    (μ := volume) (isOpen_ball.prod isOpen_ball)
  apply (eq.congr (increment_integral h)).contDiffAt
  rw [ball_prod_same]
  exact ball_mem_nhds _ hr

omit [CompleteSpace F] in
theorem regular_of_smooth {T : E →L[ℝ] F} (hg : ContDiffAt ℝ 1 g.uncurry (0,x₀))
    (hT : HasFDerivAt (g 0) T x₀) : RegularAt g x₀ T := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by simp))
  have nb : ball (0 : ℝ) r ×ˢ ball x₀ r ∈ 𝓝 (0,x₀) := by
    rw [ball_prod_same]; exact ball_mem_nhds _ hr
  have hc : ContDiffOn ℝ 1 g.uncurry (ball (0 : ℝ) r ×ˢ ball x₀ r) := by
    rw [ball_prod_same]
    exact fun _ hx => (h hx).contDiffWithinAt
  constructor
  · filter_upwards [ball_mem_nhds (0,x₀) hr] with z hz
    exact (h hz).differentiableAt_one.comp (f := fun x : E => (z.1,x)) z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)
  · have a := (hc.fderiv_right (n := 0) isOpen_ball).continuousOn.continuousAt nb
    rw [← hT.fderiv]
    exact a

end LieMemory
