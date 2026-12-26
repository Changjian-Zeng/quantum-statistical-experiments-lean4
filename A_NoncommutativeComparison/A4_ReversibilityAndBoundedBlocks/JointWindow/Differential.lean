import OrbitRank
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace LieMemory
open Module Metric Filter Topology

abbrev Coordinates (p : ℕ) := Fin p → ℝ
variable {p : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def tangent (Y : Fin p → F) : Coordinates p →L[ℝ] F :=
  LinearMap.toContinuousLinearMap {
    toFun x := ∑ i, x i • Y i
    map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' r x := by simp [Finset.smul_sum,mul_smul] }

omit [FiniteDimensional ℝ F] in
theorem tangent_injective {Y : Fin p → F} (li : LinearIndependent ℝ Y) :
    Function.Injective (tangent Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact funext ((Fintype.linearIndependent_iff.mp li) x hx)

theorem quantitative_injective (T : E →L[ℝ] F) (inj : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 2*c*‖x‖ ≤ ‖T x‖ := by
  obtain ⟨Q,hq⟩ := LinearMap.exists_leftInverse_of_injective T.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  let B := Q.toContinuousLinearMap
  let k := ‖B‖ + 1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨(2*k)⁻¹,by positivity,fun x => ?_⟩
  have e : B (T x) = x := LinearMap.congr_fun hq x
  have h := B.le_opNorm (T x)
  rw [e] at h
  rw [mul_comm 2,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  unfold k
  nlinarith [norm_nonneg (T x)]

def RegularAt (f : ℝ → E → F) (x₀ : E) (T : E →L[ℝ] F) : Prop :=
  (∀ᶠ z : ℝ × E in 𝓝 (0,x₀), DifferentiableAt ℝ (f z.1) z.2) ∧
  Tendsto (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (𝓝 (0,x₀)) (𝓝 T)

def movingPoint (σ : F) (f : ℝ → E → F) (t : ℝ) (x : E) := σ + t • f t x

theorem local_separation {T : E →L[ℝ] F} (inj : Function.Injective T)
    {f : ℝ → E → F} {x₀ : E} (reg : RegularAt f x₀ T) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, ∀ σ : F,
      c * t * dist x y ≤ dist (movingPoint σ f t x) (movingPoint σ f t y) := by
  obtain ⟨c,hc,lb⟩ := quantitative_injective _ inj
  have h : ∀ᶠ z : ℝ × E in 𝓝 (0,x₀), DifferentiableAt ℝ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2 - T‖ ≤ c := by
    filter_upwards [reg.1,reg.2.eventually (closedBall_mem_nhds T hc)] with z dz hz
    exact ⟨dz,by simpa only [mem_closedBall,dist_eq_norm] using hz⟩
  obtain ⟨δ,hδ,hbox⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,c,by positivity,hc,?_⟩
  intro t ht ht' x hx y hy σ
  have der (z : E) (hz : z ∈ closedBall x₀ (δ/2)) :
      DifferentiableAt ℝ (f t) z ∧ ‖fderiv ℝ (f t) z - T‖ ≤ c := by
    apply hbox (a := (t,z))
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨by linarith,(mem_closedBall.mp hz).trans_lt (by linarith)⟩
  have mv := (convex_closedBall x₀ (δ/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (der z hz).1.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (der z hz).2) hy hx
  have low := lb (x-y)
  have tri := norm_sub_norm_le (T (x-y)) (f t x-f t y)
  rw [norm_sub_rev] at mv
  have inequality : c * ‖x-y‖ ≤ ‖f t x-f t y‖ := by linarith
  rw [movingPoint,movingPoint,dist_add_left,dist_eq_norm,dist_eq_norm,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm c,mul_assoc]
  exact mul_le_mul_of_nonneg_left inequality ht.le

end LieMemory
