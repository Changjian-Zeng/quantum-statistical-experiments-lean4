import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Complex.Liouville

/-! A local representative of a holomorphic function modulo a subspace suffices.
The closure of the subspace need not be an algebra, nor invariant under x. -/
noncomputable section
namespace QuantumSpectral.Interpolation
open Filter
open scoped Topology

theorem liouville_approx {B : Type} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (S : Submodule ℂ B) (x e : B) (d : ℂ → B)
    (h : ∀ z : ℂ, ∃ D : ℂ → B, DifferentiableAt ℂ D z ∧ ∀ᶠ w in 𝓝 z, d w - D w ∈ S)
    (hinf : ∀ᶠ w in Filter.cocompact ℂ, d w - (resolvent x w * (-e)) ∈ S) :
    e ∈ S.topologicalClosure := by
  let T := S.topologicalClosure
  have hT : IsClosed (T : Set B) := S.isClosed_topologicalClosure
  let q := T.mkQL
  have eq {u v : B} (huv : u-v ∈ S) : q u = q v := by
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero T).mpr (S.le_topologicalClosure huv)
  have hd : Differentiable ℂ (q ∘ d) := by
    intro z
    obtain ⟨D,hD,localD⟩ := h z
    have same : q ∘ d =ᶠ[𝓝 z] q ∘ D := localD.mono fun _ hw => eq hw
    exact (q.differentiableAt.comp z hD).congr_of_eventuallyEq same
  have hR : Tendsto (resolvent x) (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using
      spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) x
  have hr : Tendsto (fun w : ℂ => resolvent x w * (-e)) (cocompact ℂ) (𝓝 0) := by
    simpa only [zero_mul] using hR.mul_const (-e)
  have hq : Tendsto (q ∘ d) (cocompact ℂ) (𝓝 0) := by
    have hh := (q.continuous.tendsto 0).comp hr
    rw [map_zero] at hh
    exact hh.congr' (hinf.mono fun _ hw => (eq hw).symm)
  have hv : ∀ᶠ w in cocompact ℂ, IsUnit (algebraMap ℂ B w - x) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (spectrum.eventually_isUnit_resolvent (𝕜 := ℂ) x).mono fun _ hw =>
      spectrum.isUnit_resolvent.mpr hw
  have ht : Tendsto (fun w : ℂ => (1+x*resolvent x w)*(-e)) (cocompact ℂ) (𝓝 (-e)) := by
    simpa only [mul_zero, add_zero, one_mul] using
      (tendsto_const_nhds (x:=(1:B)) |>.add (hR.const_mul x)).mul_const (-e)
  have hm : -e ∈ T := by
    apply hT.mem_of_tendsto ht
    filter_upwards [hv,hinf] with w hw he
    have hz : q (resolvent x w * (-e)) = 0 :=
      (eq he).symm.trans (hd.apply_eq_of_tendsto_cocompact w hq)
    have heq : 1+x*resolvent x w = algebraMap ℂ B w * resolvent x w := by
      have hrw : (algebraMap ℂ B w - x)*resolvent x w = 1 := Ring.mul_inverse_cancel _ hw
      rw [sub_mul] at hrw
      exact (sub_eq_iff_eq_add.mp hrw).symm
    rw [heq,mul_assoc,← Algebra.smul_def]
    exact T.smul_mem w ((Submodule.Quotient.mk_eq_zero T).mp hz)
  simpa only [neg_neg] using T.neg_mem hm

end QuantumSpectral.Interpolation
