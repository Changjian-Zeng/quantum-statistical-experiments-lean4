import QuantumSpectral.AnalyticPatch
import QuantumSpectral.LocalLift
import QuantumSpectral.IdemCorrection
import QuantumSpectral.FiberInduction
import QuantumSpectral.GlueLiouville

noncomputable section
open WeakDual Filter
open scoped Classical Topology
namespace QuantumSpectral.Interpolation
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem patch_inf (x : A) (e : Boundary A) :
    ∀ᶠ z in cocompact ℂ, Patch x e z (fun w => resolvent (gelfandTransform ℂ A x) w * (-e)) := by
  let y := gelfandTransform ℂ A x
  have hu : ∀ᶠ z in cocompact ℂ, IsUnit (pivot y z) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (spectrum.eventually_isUnit_resolvent (𝕜 := ℂ) y).mono fun _ hw =>
      spectrum.isUnit_resolvent.mpr hw
  filter_upwards [hu] with z hz
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
  · exact Eventually.of_forall fun w =>
      ⟨differentiableAt_const _,differentiableAt_const _,by simp⟩
  · have hn : ∀ᶠ w in 𝓝 z, IsUnit (pivot y w) :=
      (pivot_diff y z).continuousAt.eventually (Units.isOpen.eventually_mem hz)
    filter_upwards [hn] with w hw
    refine ⟨((pivot_diff y w).inverse hw).mul_const (-e), ?_⟩
    change gelfandTransform ℂ A 0 - e = pivot y w * (Ring.inverse (pivot y w) * (-e))
    rw [map_zero,zero_sub,← mul_assoc,Ring.mul_inverse_cancel _ hw,one_mul]

theorem patch_close (x : A) (e : Boundary A) (p : ∀ z, ∃ D, Patch x e z D) :
    e ∈ (LinearMap.range (gelfandTransform ℂ A).toLinearMap).topologicalClosure := by
  choose D hD using p
  apply liouville_approx _ (gelfandTransform ℂ A x) e (fun w => D w w)
  · intro z
    have hd : DifferentiableAt ℂ (D z) z := by
      obtain ⟨_,_,_,hd⟩ := hD z
      exact hd.self_of_nhds.1
    exact ⟨D z,hd,(hD z).near.mono fun w hw => patch_unique (hD w) hw⟩
  · exact (patch_inf x e).mono fun w hw => patch_unique (hD w) hw

theorem glue : FiberStep := by
  intro A _ _ _ x U hu hf
  let e : Boundary A := ⟨Uᶜ.indicator (fun _ => (1 : ℂ)),hu.compl.continuous_indicator continuous_const⟩
  have ee (φ : characterSpace ℂ A) : e φ = (if φ ∈ U then (0:ℂ) else 1) := by
    by_cases hm : φ ∈ U <;> simp [e,Set.indicator,hm]
  have idem : e * e = e := by
    apply ContinuousMap.ext
    intro φ
    rw [ContinuousMap.mul_apply,ee]
    split <;> simp
  have hcl := patch_close x e (by
    intro z
    obtain ⟨f,b,hg,hh⟩ := local_lift x U z (hf z)
    exact patch_exists x e idem z f b hg (fun φ hp => (hh φ hp).trans (ee φ).symm))
  apply idem_of_approx
  intro ε hε
  obtain ⟨y,⟨a,ha⟩,hy⟩ :=
    Metric.mem_closure_iff.mp (show e ∈ closure ((LinearMap.range (gelfandTransform ℂ A).toLinearMap) : Set (Boundary A)) from hcl) ε hε
  subst y
  refine ⟨a,fun φ => ?_⟩
  rw [← ee φ]
  rw [dist_comm,dist_eq_norm] at hy
  exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (gelfandTransform ℂ A a - e) φ) hy

theorem shilov : QuantumSpectral.ShilovPrinciple := shilov_of_fiberStep glue
end QuantumSpectral.Interpolation
