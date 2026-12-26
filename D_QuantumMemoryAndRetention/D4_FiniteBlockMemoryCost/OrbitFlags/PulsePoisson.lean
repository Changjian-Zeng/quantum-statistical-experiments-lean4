import PulseKernel
import HalfKernel
import HalfRay
import ArcNull

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Metric Filter Topology Complex
open scoped ComplexConjugate ENNReal

theorem pulse_mirror_arc {t : ℝ} (ht : t ∈ Set.Ioo (-(1:ℝ)/4) (1/4)) :
    fourier 1 (mirrorPoint (t : BoundaryCircle)) =
      stripCoordinate (-1 + I*(2*(rightArc t/2):ℝ)) := by
  have h : fourier 1 (t : BoundaryCircle) = stripCoordinate (1 + I * rightArc t) :=
    right_height_injective (circle_first_norm _) (stripCoordinate_right _)
      (arc_character_pos ht) (strip_height _).1 (strip_height _).2.symm
  rw [mirror_character,h,mul_div_cancel₀ _ two_ne_zero]
  have q : conj (4:ℂ) = 4 := by exact_mod_cast Complex.conj_ofReal 4
  rw [stripCoordinate,stripCoordinate,← tan_conj,← tan_neg,map_div₀,map_mul,
    map_add,map_mul,conj_ofReal,map_one,conj_I,conj_ofReal,q]
  congr 1
  ring

theorem pulse_arc_average {x : ℝ} (hx : 0 < x) (hx' : 2*x ≤ 1) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) {V : BoundaryCircle → ℝ} (hi : Integrable V circleLaw)
    (hn : ∀ᵐ t ∂circleLaw, 0 ≤ V t)
    (hl : ∀ u : ℝ, ∀ t : BoundaryCircle,
      fourier 1 t = stripCoordinate (-1 + I*(2*u:ℝ)) →
        V t = poissonKernel 0 (stripCoordinate (2*(x:ℂ)-1)) (fourier 1 t) * g u) :
    (∫ t in Set.Icc (-1:ℝ) 1, leftKernel x t * g t) ≤ ∫ t, V t ∂circleLaw := by
  let s := Set.Ioo (-(1:ℝ)/4) (1/4)
  have h := AddCircle.measurePreserving_mk 1 (-1/4)
  rw [show (-1/4 : ℝ) + 1 = 3/4 by norm_num,volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one,one_smul] at h
  have hsub : s ⊆ Set.Ioc (-(1:ℝ)/4) (3/4) :=
    Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc le_rfl (by norm_num))
  have hpos : ∀ᵐ t : ℝ ∂volume.restrict s, 0 ≤ V (t : BoundaryCircle) :=
    (h.quasiMeasurePreserving.ae hn).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hf : IntegrableOn (fun t : ℝ => V (t : BoundaryCircle) + V (mirrorPoint t)) s := by
    have ht := hi.add (mirror_preserving.integrable_comp_of_integrable hi)
    exact (h.integrable_comp_of_integrable ht).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  rw [← integral_indicator measurableSet_Icc,← half_substitution,circle_arc_fold hi]
  refine integral_mono_of_nonneg ?_ hf ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (div_nonneg (by norm_num) (jacCos_pos t ht).le)
      (Set.indicator_nonneg (fun u _ => mul_nonneg (kernel_nonneg hx hx' u) (hg u)) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,hpos] with t ht hp
    refine le_add_of_nonneg_of_le hp ?_
    rw [hl _ _ (pulse_mirror_arc ht),half_kernel hx hx' ht,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (jacCos_pos t ht).le)
    exact Set.indicator_le_self' (fun u _ => mul_nonneg (kernel_nonneg hx hx' u) (hg u)) _

theorem half_height_ae {p : ℝ → Prop} (h : ∀ᵐ u : ℝ, p u) :
    ∀ᵐ u : ℝ, p (u/2) := by
  let G := fun u : ℝ => 2*u
  have hd : DifferentiableOn ℝ G {u | ¬p u} := by unfold G; fun_prop
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (ae_iff.mp h)
  refine ae_iff.mpr (measure_mono_null ?_ hz)
  intro u hu
  exact ⟨u/2,hu,mul_div_cancel₀ u two_ne_zero⟩

theorem half_comparison {F : ℂ → ℂ}
    (ha : ∀ z : ℂ, 0 < z.re → z.re < 1 → AnalyticAt ℂ F z)
    (hb : ∃ C : ℝ, ∀ z : ℂ, 0 < z.re → z.re < 1 → ‖F z‖ ≤ C)
    (hl : ∀ u : ℝ, ContinuousAt F (Complex.I*u) ∧ (F (Complex.I*u)).re ≤ 1)
    (hr : ∀ᵐ u : ℝ, ∃ V : ℂ, V.re ≤ 1 ∧ ∀ C : ℝ, 0 ≤ C →
      Tendsto F (𝓝[stripCone (1+Complex.I*u) C] (1+Complex.I*u)) (𝓝 V)) :
    (∀ x : ℝ, 0 < x → 2*x ≤ 1 → (F (x:ℂ)).re ≤ 1) ∧
    LeftComparison (fun u : ℝ => 1 - (F (Complex.I*u)).re)
      (fun x : ℝ => 1 - (F (x:ℂ)).re) := by
  let G (z : ℂ) := 1 - F (halfChart z)
  have hag : AnalyticOnNhd ℂ G (ball 0 1) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    obtain ⟨a,b⟩ := halfChart_mem hz
    exact analyticAt_const.sub ((ha _ a b).comp (halfChart_analytic hz))
  have hbg : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨1+C,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := halfChart_mem hz
    exact (norm_sub_le _ _).trans (add_le_add norm_one.le (hC _ a b))
  let U (t : BoundaryCircle) :=
    limUnder (𝓝[<] (1:ℝ)) (fun r : ℝ => G (r * fourier 1 t))
  have left (u : ℝ) (t : BoundaryCircle) (e : fourier 1 t = stripCoordinate (-1+I*(2*u:ℝ))) :
      Tendsto (fun r : ℝ => G (r * fourier 1 t)) (𝓝[<] 1) (𝓝 (1 - F (I*u))) := by
    rw [e]
    exact tendsto_const_nhds.sub ((hl u).1.tendsto.comp (half_left_ray u))
  have hu : ∀ᵐ t ∂circleLaw, 0 ≤ (U t).re ∧
      Tendsto (fun r : ℝ => G (r * fourier 1 t)) (𝓝[<] 1) (𝓝 (U t)) := by
    apply real_edges_ae
    filter_upwards [half_height_ae hr] with u hu
    intro t ht
    have eq : (2*(u/2):ℝ) = u := mul_div_cancel₀ _ two_ne_zero
    rcases ht with h|h
    · obtain ⟨V,hV,lim⟩ := hu
      obtain ⟨C,hC,ray⟩ := half_right_ray (u/2)
      have he : Tendsto (fun r : ℝ => G (r * fourier 1 t)) (𝓝[<] 1) (𝓝 (1 - V)) := by
        rw [eq] at ray
        rw [h]
        exact tendsto_const_nhds.sub ((lim C hC).comp ray)
      rw [show U t = 1 - V from he.limUnder_eq]
      exact ⟨by rw [sub_re,one_re]; exact sub_nonneg.mpr hV,he⟩
    · have he := left (u/2) t (by rw [eq,h])
      rw [show U t = 1 - F (I*(u/2:ℝ)) from he.limUnder_eq]
      exact ⟨by rw [sub_re,one_re]; exact sub_nonneg.mpr (hl _).2,he⟩
  have both (x : ℝ) (hx : 0 < x) (hx' : 2*x ≤ 1) :
      (F (x:ℂ)).re ≤ 1 ∧
        (∫ u in Set.Icc (-1:ℝ) 1, leftKernel x u * (1 - (F (I*u)).re)) ≤ 1 - (F (x:ℂ)).re := by
    let w := stripCoordinate (2*(x:ℂ)-1)
    have hxw : |(2*(x:ℂ)-1).re| < 1 := by
      rw [two_mul,sub_re,add_re,ofReal_re,one_re,abs_lt]
      constructor <;> linarith
    have hw : ‖w‖ < 1 := stripCoordinate_norm hxw
    obtain ⟨hi,hg⟩ := pulse_poisson_integral hag hbg (U := U) (hu.mono fun _ h => h.2) hw
    let V (t : BoundaryCircle) := (poissonKernel 0 w (fourier 1 t) • U t).re
    have hv : Integrable V circleLaw := hi.re
    have hn : ∀ᵐ t ∂circleLaw, 0 ≤ V t := by
      filter_upwards [hu] with t ht
      unfold V
      rw [real_smul,re_ofReal_mul]
      exact mul_nonneg ((pulse_density hw).2 t) ht.1
    have he : (∫ t, V t ∂circleLaw) = 1 - (F (x:ℂ)).re := by
      refine (integral_re hi).trans ?_
      rw [hg]
      change (G w).re = _
      unfold G w
      rw [halfChart_inverse hxw.le,sub_re,one_re]
    constructor
    · exact sub_nonneg.mp (he ▸ integral_nonneg_of_ae hn)
    · rw [← he]
      refine pulse_arc_average hx hx' (fun u => sub_nonneg.mpr (hl u).2) hv hn ?_
      intro u t ht
      unfold V
      rw [real_smul,re_ofReal_mul,show U t = 1 - F (I*u) from (left u t ht).limUnder_eq,
        sub_re,one_re]
  exact ⟨fun x h k => (both x h k).1,fun x h k => (both x h k).2⟩

end LieMemory
