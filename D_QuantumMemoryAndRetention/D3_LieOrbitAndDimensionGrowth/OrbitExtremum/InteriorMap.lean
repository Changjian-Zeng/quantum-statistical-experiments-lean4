import Differential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace LieMemory
open Module Metric Filter Topology Set
variable {p : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {f : Coordinates p → F}

theorem derivative_surjects (h : ContDiffAt ℝ 1 f 0)
    (full : Function.Surjective (fderiv ℝ f 0)) :
    ∀ᶠ x in 𝓝 (0 : Coordinates p), Function.Surjective (fderiv ℝ f x) ∧
      map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨S,s⟩ := LinearMap.exists_rightInverse_of_surjective (fderiv ℝ f 0).toLinearMap
    (LinearMap.range_eq_top.mpr full)
  let R := S.toContinuousLinearMap
  let G := fun x => (fderiv ℝ f x).comp R
  have id : ∀ z, G 0 z = z := fun z => LinearMap.congr_fun s z
  have inj : Function.Injective (G 0) := by
    intro z w e
    rwa [id,id] at e
  have c : ContinuousAt G 0 :=
    (h.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have op : IsOpen {L : F →L[ℝ] F | Function.Injective L} :=
    ContinuousLinearMap.isOpen_injective
  have a : ∀ᶠ x in 𝓝 (0 : Coordinates p), Function.Injective (G x) :=
    c.eventually (op.mem_nhds inj)
  filter_upwards [a,h.eventually (by norm_num)] with x b hx
  have surj : Function.Surjective (fderiv ℝ f x) := by
    intro y
    obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (f := (G x).toLinearMap) b y
    exact ⟨R z,hz⟩
  exact ⟨surj,(hx.hasStrictFDerivAt_fderiv one_ne_zero).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr surj)⟩

omit [FiniteDimensional ℝ F] in
theorem axes_generate {Y : Fin p → F} (h : ContDiffAt ℝ 1 f 0)
    (axis : ∀ j, HasDerivWithinAt (fun t : ℝ => f (t • Pi.single j 1))
      (Y j) (Set.Ioi 0) 0)
    (span : Submodule.span ℝ (Set.range Y) = ⊤) :
    Function.Surjective (fderiv ℝ f 0) := by
  apply (LinearMap.range_eq_top (f := (fderiv ℝ f 0).toLinearMap)).mp
  refine top_unique ?_
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  let v : Coordinates p := Pi.single j 1
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have m : HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (zero_smul _ _).symm
  exact ⟨v,(m.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    ((axis j).derivWithin (uniqueDiffWithinAt_Ioi 0))⟩

def amplitudeBox (p : ℕ) (t : ℝ) : Set (Coordinates p) :=
  {x | ∀ i, 0 < x i ∧ x i < t}

theorem amplitude_open (t : ℝ) : IsOpen (amplitudeBox p t) := by
  rw [amplitudeBox,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_Ioo.preimage (continuous_apply i)

theorem amplitude_nonempty {t : ℝ} (ht : 0 < t) : (amplitudeBox p t).Nonempty :=
  ⟨fun _ => t/2,fun _ => ⟨half_pos ht,half_lt_self ht⟩⟩

theorem amplitude_interior (h : ContDiffAt ℝ 1 f 0)
    (full : Function.Surjective (fderiv ℝ f 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < min ε 1 ∧
      (∀ x ∈ amplitudeBox p t, Function.Surjective (fderiv ℝ f x) ∧
        map f (𝓝 x) = 𝓝 (f x)) ∧
      IsOpen (f '' amplitudeBox p t) ∧ (f '' amplitudeBox p t).Nonempty := by
  obtain ⟨δ,hd,b⟩ := Metric.mem_nhds_iff.mp (derivative_surjects h full)
  obtain ⟨t,ht,u⟩ := exists_between (show 0 < min δ (min ε 1) by positivity)
  have v (x) (hx : x ∈ amplitudeBox p t) :
      Function.Surjective (fderiv ℝ f x) ∧ map f (𝓝 x) = 𝓝 (f x) := by
    apply b
    rw [mem_ball_zero_iff,pi_norm_lt_iff hd]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (hx i).1]
    exact (hx i).2.trans (lt_min_iff.mp u).1
  refine ⟨t,ht,(lt_min_iff.mp u).2,v,?_,(amplitude_nonempty ht).image f⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  rw [← (v x hx).2]
  exact Filter.image_mem_map ((amplitude_open t).mem_nhds hx)

end LieMemory
