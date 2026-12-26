import Continuation
import PulseKernel

noncomputable section
namespace QuantumCommon
open LieMemory Matrix MeasureTheory AddCircle Filter Topology Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {d : ℕ} (S : LineData d)

def pulseCenter (w : ℂ) := S.P (boundaryHeight w)

def pulseDisk (w : ℂ) : Space d :=
  pulseCenter S w + ∫ t, centeredKernel (fourier (-1)) S.forward
    (fun t => (S.backward t)ᴴ) (pulseCenter S) w t ∂circleLaw

def pulseExtension (z : ℂ) : Space d := pulseDisk S (stripCoordinate z)

theorem pulse_adjoint_integrable :
    Integrable (fun t => (S.backward t)ᴴ) circleLaw :=
  S.backward_memLp.star.integrable le_top

theorem pulse_forward_integrable : Integrable S.forward circleLaw := by
  refine (S.pair.jump_integrable.add (pulse_adjoint_integrable S)).congr ?_
  exact ae_of_all _ fun t => sub_add_cancel _ _

theorem pulse_disk_interior {w : ℂ} (hw : ‖w‖ < 1) :
    pulseDisk S w = diskMatrix S.forward w := by
  let v := fun t : BoundaryCircle => (1 - fourier (-1) t * w)⁻¹
  let b := fun t => v t • (S.backward t)ᴴ
  let g := fun t => v t • S.forward t
  let W := pulseCenter S w
  have vc : Continuous v :=
    (continuous_const.sub ((fourier (-1)).continuous.mul continuous_const)).inv₀
        (disk_factor_ne hw (-1))
  let V : C(BoundaryCircle,ℂ) := ⟨v,vc⟩
  have hb : Integrable b circleLaw := (pulse_adjoint_integrable S).bdd_smul (φ := V) ‖V‖
    vc.aestronglyMeasurable (ae_of_all _ V.norm_coe_le_norm)
  have hg : Integrable g circleLaw := (pulse_forward_integrable S).bdd_smul (φ := V) ‖V‖
    vc.aestronglyMeasurable (ae_of_all _ V.norm_coe_le_norm)
  have ib : (∫ t, b t ∂circleLaw) = 1 := by
    apply Matrix.ext
    intro i j
    let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact (e.integral_comp_comm hb).symm.trans (S.pair.jump_adjoint hw i j)
  have ig : (∫ t, g t ∂circleLaw) = diskMatrix S.forward w := by
    apply Matrix.ext
    intro i j
    let e : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    exact (e.integral_comp_comm hg).symm.trans
      (diskSeries_cauchy (S.pair.transposed.forward.1 j i) hw).symm
  have eq (t) : centeredKernel (fourier (-1)) S.forward
      (fun t => (S.backward t)ᴴ) (pulseCenter S) w t = g t - W * b t := by
    unfold centeredKernel g W b v
    rw [smul_sub,Matrix.mul_smul]
  have em : (∫ t, W * b t ∂circleLaw) = W * (∫ t, b t ∂circleLaw) :=
    (ContinuousLinearMap.mul ℂ (Space d) W).integral_comp_comm hb
  unfold pulseDisk
  simp_rw [eq]
  rw [integral_sub hg (hb.const_mul W),em,ib,ig,Matrix.mul_one,add_sub_cancel]

theorem pulse_extension_interior {z : ℂ} (hz : |z.re| < 1) :
    pulseExtension S z = stripMatrix S.forward z :=
  pulse_disk_interior S (stripCoordinate_norm hz)

theorem pulse_extension_analytic {z : ℂ} (hz : |z.re| < 1) :
    AnalyticAt ℂ (pulseExtension S) z := by
  apply (S.pair.forward z hz).congr
  have hc : Continuous (fun v : ℂ => |v.re|) := continuous_re.abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with v hv
  exact (pulse_extension_interior S hv).symm

theorem pulse_center_smooth (hc : ContDiff ℝ 1 S.P) {w : ℂ} (hw : 0 < w.re)
    (hn : ‖w‖ = 1) : ContDiffAt ℝ 1 (pulseCenter S) w := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hn,one_pow]
  have ha : 0 < 1 + w.im := by nlinarith [sq_pos_of_pos hw]
  have hb : 0 < 1 - w.im := by nlinarith [sq_pos_of_pos hw]
  have hm : ContDiffAt ℝ 1 (fun z : ℂ => z.im) w := imCLM.contDiff.contDiffAt
  have u : ContDiffAt ℝ 1 (fun z : ℂ => (1+z.im)/(1-z.im)) w :=
    (contDiffAt_const.add hm).div (contDiffAt_const.sub hm) hb.ne'
  have v : ContDiffAt ℝ 1 boundaryHeight w :=
    (u.log (div_pos ha hb).ne').div contDiffAt_const Real.pi_ne_zero
  exact hc.contDiffAt.comp w v

theorem pulse_disk_continuous (hc : ContDiff ℝ 1 S.P) {w : ℂ} (hw : 0 < w.re)
    (hn : ‖w‖ = 1) : ContinuousAt (pulseDisk S) w := by
  have hd := pulse_center_smooth S hc hw hn
  have he : ∀ᵐ t ∂circleLaw, 0 < (fourier 1 t).re →
      S.forward t = pulseCenter S (fourier 1 t) * (S.backward t)ᴴ := by
    filter_upwards [S.pair.jump_ae] with t h ht
    rw [circleData,edgeField,ite_eq_left ht,sub_mul,Matrix.one_mul] at h
    exact sub_left_inj.mp h
  have hne : ∀ᵐ t ∂circleLaw, fourier 1 t ≠ w := by
    rw [ae_iff]
    apply Set.Subsingleton.measure_zero
    intro t ht u hu
    change ¬fourier 1 t ≠ w at ht
    change ¬fourier 1 u ≠ w at hu
    have h := (not_not.mp ht).trans (not_not.mp hu).symm
    rw [fourier_one,fourier_one,Circle.coe_inj] at h
    exact injective_toCircle one_ne_zero h
  exact hd.continuousAt.add (centered_continuity (pulse_forward_integrable S)
    (pulse_adjoint_integrable S) (fourier (-1)).continuous.measurable
    (fun t z => cauchy_gap z t) he hne hw hd)

theorem pulse_extension_edge (hc : ContDiff ℝ 1 S.P) (u : ℝ) :
    ContinuousAt (pulseExtension S) (1 + I * u) :=
  (pulse_disk_continuous S hc (strip_height u).1 (stripCoordinate_right u)).comp
    (stripCoordinate_edge_continuous (by simp))

theorem pulse_boundary_value (hc : ContDiff ℝ 1 S.P) (u : ℝ) :
    pulseExtension S (1 + I * u) * (pulseExtension S (1 + I * u))ᴴ = S.P u := by
  let F (u : ℝ) := pulseExtension S (1 + I * u)
  have hf : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    exact (pulse_extension_edge S hc v).comp (f := fun t : ℝ => 1 + I * t) (by fun_prop)
  have he : (fun t => F t * (F t)ᴴ) =ᵐ[volume] S.P := by
    filter_upwards [edge_traces S] with t ht
    have hlim : StripLimit (stripMatrix S.forward) (1 + I * t) (F t) := by
      intro c _
      refine (pulse_extension_edge S hc t).continuousWithinAt.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact pulse_extension_interior S hz.1
    have := strip_right_neBot t
    have ha := tendsto_nhds_unique (hlim 1 zero_le_one) (ht.1 1 zero_le_one)
    rw [ha]
    exact ht.2.2.2.2
  exact congrFun (Measure.eq_of_ae_eq he (hf.mul hf.star) hc.continuous) u

end QuantumCommon
