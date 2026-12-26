import QuantumSpectral.FiberTypes
import QuantumSpectral.LocalRoot
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

noncomputable section
namespace QuantumSpectral.Interpolation
open WeakDual Filter
open scoped Classical Topology
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A local correction for a small residual in a Banach algebra. -/
theorem small_defect (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    ∃ g : A → A, ∃ δ : ℝ, 0 < δ ∧ ∀ d : A, ‖d‖ < δ →
      DifferentiableAt ℂ g d ∧ IsUnit (1+g d) ∧
      d + (1 + 4*d) * (g d + g d * g d) = 0 := by
  obtain ⟨f,hf,h⟩ := quad_local A
  let t : A → A := fun d => 1 + 4*d
  let u : A → A := fun d => -d * Ring.inverse (t d)
  have ht (d : A) : DifferentiableAt ℂ t d := by
    exact (differentiableAt_id.const_mul _).const_add _
  have dt (d : A) (hu : IsUnit (t d)) : DifferentiableAt ℂ u d :=
    differentiableAt_id.neg.mul ((differentiableAt_inverse (𝕜:=ℂ) hu).comp d (ht d))
  have ut : IsUnit (t 0) := by simp [t]
  have u0 : u 0 = 0 := by simp [u]
  have tt : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using (dt 0 ut).continuousAt.tendsto
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf] using h.self_of_nhds.1.continuousAt.tendsto
  have h1 : ∀ᶠ d in 𝓝 (0:A), IsUnit (t d) :=
    (ht _).continuousAt.eventually (Units.isOpen.eventually_mem ut)
  have ho : ∀ᶠ d in 𝓝 (0:A), IsUnit (1+f (u d)) := by
    have h2 : Tendsto (fun d => 1+f (u d)) (𝓝 (0:A)) (𝓝 1) := by
      simpa only [Function.comp_apply,add_zero] using (tendsto_const_nhds (x:=(1:A))).add (tf.comp tt)
    exact h2.eventually (Units.isOpen.eventually_mem (show IsUnit (1:A) from isUnit_one))
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp ((h1.and ho).and (tt.eventually h))
  refine ⟨f ∘ u, δ,hδ, fun d hd => ?_⟩
  obtain ⟨⟨hunit,ho'⟩,hdiff,hid,_⟩ := sub (show d ∈ Metric.ball (0:A) δ by
    rwa [Metric.mem_ball,dist_zero_right])
  refine ⟨hdiff.comp d (dt _ hunit),ho',?_⟩
  change d + t d * (f (u d) + f (u d) * f (u d)) = 0
  rw [hid]
  change d + t d * (-d * Ring.inverse (t d)) = 0
  rw [mul_left_comm, Ring.mul_inverse_cancel _ hunit, mul_one, add_neg_cancel]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem correct_eq (a q b s : A)
    (h : (a*a-a-s*b)+(1+4*(a*a-a-s*b))*(q+q*q) = 0) :
    (a+(2*a-1)*q)*(a+(2*a-1)*q)-(a+(2*a-1)*q) = s*(b*(1+4*(q+q*q))) := by
  linear_combination h

/-- One lift and one analytic defect witness on a full neighbourhood of z. -/
theorem local_lift (x : A) (U : Set (characterSpace ℂ A)) (z : ℂ)
    (hf : FiberIdem x U z) :
    ∃ h b : ℂ → A,
      (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w ∧ DifferentiableAt ℂ b w ∧
        h w * h w - h w = (algebraMap ℂ A w - x)*b w) ∧
      ∀ φ : characterSpace ℂ A, φ x = z → φ (h z) = (if φ ∈ U then 0 else 1) := by
  obtain ⟨g,δ,hδ,hg⟩ := small_defect A
  obtain ⟨a,b,small,fiber⟩ := hf δ hδ
  let d : ℂ → A := fun w => a*a-a-(algebraMap ℂ A w-x)*b
  let q := g ∘ d
  have da (w : ℂ) : DifferentiableAt ℂ (algebraMap ℂ A) w := by
    have h : (algebraMap ℂ A : ℂ → A) = fun t : ℂ => t • (1:A) :=
      funext fun t => by rw [Algebra.smul_def,mul_one]
    rw [h]
    exact differentiableAt_id.smul_const _
  have dd (w : ℂ) : DifferentiableAt ℂ d w :=
    (differentiableAt_const _).sub (((da w).sub_const x).mul_const b)
  have hs : ∀ᶠ w in 𝓝 z, ‖d w‖ < δ :=
    (dd z).continuousAt.norm.eventually (gt_mem_nhds small)
  refine ⟨fun w => a+(2*a-1)*q w, fun w => b*(1+4*(q w+q w*q w)), ?_, ?_⟩
  · filter_upwards [hs] with w hw
    obtain ⟨hder,_,e⟩ := hg _ hw
    have dq : DifferentiableAt ℂ q w := hder.comp w (dd w)
    exact ⟨(dq.const_mul _).const_add _, (((dq.add (dq.mul dq)).const_mul _).const_add _).const_mul _,
      correct_eq a (q w) b _ e⟩
  intro φ hφ
  have he : φ (d z) = 0 := by
    simp only [d, map_sub, map_mul, AlgHomClass.commutes, fiber φ hφ, hφ]
    split <;> simp
  obtain ⟨_,hu,eq⟩ := hg _ small
  have hn : 1 + φ (q z) ≠ 0 := by simpa only [map_add, map_one, q, Function.comp_apply, d] using (hu.map φ).ne_zero
  have hq : (1+φ (q z)) * φ (q z) = 0 := by
    change d z + (1+4*d z)*(q z + q z*q z) = 0 at eq
    have eq' := congrArg φ eq
    simpa only [map_add,map_mul,he,mul_zero,add_zero,map_one,one_mul,zero_add,map_zero,
      add_mul,zero_mul] using eq'
  have h0 := (mul_eq_zero.mp hq).resolve_left hn
  simp only [map_add, map_mul, h0, mul_zero, add_zero, fiber φ hφ]
end QuantumSpectral.Interpolation
