import CompleteReturn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace LieMemory
open Real Filter MeasureTheory Topology

def rightDensity (u : ℝ) := π / (2 * (cosh (π * u) + 1))

def rightKernel (x u : ℝ) := sin (π * x) / (2 * (cosh (π * u) + cos (π * x)))

theorem rightDensity_pos (u : ℝ) : 0 < rightDensity u := by
  unfold rightDensity
  have h := cosh_pos (π * u)
  positivity

theorem rightDensity_continuous : Continuous rightDensity := by
  have c : Continuous (fun u : ℝ => 2 * (cosh (π * u) + 1)) := by fun_prop
  exact continuous_const.div c fun u => by
    change 2 * (cosh (π*u) + 1) ≠ 0
    have h := cosh_pos (π * u)
    positivity

def cumulativeRight (u : ℝ) := (exp (-(π * u)) + 1)⁻¹

theorem rightDensity_primitive (u : ℝ) :
    HasDerivAt cumulativeRight (rightDensity u) u := by
  have h := (((((hasDerivAt_id' u).const_mul π).neg).exp).add_const 1).inv
    (by have := exp_pos (-(π * u)); positivity)
  convert h using 1
  · rfl
  unfold rightDensity
  simp only [Pi.neg_apply]
  rw [cosh_eq,exp_neg]
  have h₁ := exp_pos (π*u)
  field_simp
  ring

theorem rightDensity_mass : (∫ u, rightDensity u) = 1 := by
  have ht : Tendsto cumulativeRight atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ => π * u) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos pi_pos).mpr tendsto_id
    have t := (tendsto_exp_neg_atTop_nhds_zero.comp h).add_const 1
    simpa [Function.comp_def] using! t.inv₀ (by norm_num)
  have half := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun x _ => rightDensity_primitive x) (fun x _ => (rightDensity_pos x).le) ht
  have even (x : ℝ) : rightDensity |x| = rightDensity x := by
    rw [rightDensity,rightDensity,← abs_of_pos pi_pos,← abs_mul,cosh_abs,abs_of_pos pi_pos]
  have h := integral_comp_abs (f := rightDensity)
  simp_rw [even,half] at h
  rw [h]
  norm_num [cumulativeRight]

theorem rightDensity_integrable : Integrable rightDensity := by
  by_contra h
  exact one_ne_zero (rightDensity_mass.symm.trans (integral_undef h))

theorem rightKernel_derivative (u : ℝ) :
    HasDerivAt (fun x => rightKernel x u) (rightDensity u) 0 := by
  have hh := (hasDerivAt_id' (0:ℝ)).const_mul π
  have h := hh.sin.div ((hh.cos.const_add (cosh (π * u))).const_mul 2)
    (by simp only [mul_zero,cos_zero]; have := cosh_pos (π*u); positivity)
  convert h using 1
  · rfl
  simp only [rightDensity,mul_zero,sin_zero,cos_zero,mul_one,one_mul,zero_mul,sub_zero]
  have := cosh_pos (π*u)
  field_simp

theorem rightKernel_bound {x : ℝ} (hc : 0 < cos (π*x)) (hn : x ≠ 0) (u : ℝ) :
    |x⁻¹ * rightKernel x u| ≤ 2 * rightDensity u := by
  have hc₁ := one_le_cosh (π*u)
  have den : 0 < 2 * (cosh (π*u) + cos (π*x)) := by linarith
  have den' : 0 < 2 * (cosh (π*u) + 1) := by linarith
  have hx : 0 < |x| := abs_pos.mpr hn
  rw [rightKernel,rightDensity,abs_mul,abs_inv,abs_div,abs_of_pos den]
  calc
    _ ≤ |x|⁻¹ * ((π * |x|) / (2 * (cosh (π*u) + cos (π*x)))) := by
      gcongr
      simpa only [abs_mul,abs_of_pos pi_pos] using abs_sin_le_abs (x := π*x)
    _ = π / (2 * (cosh (π*u) + cos (π*x))) := by field_simp
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ den den']
      nlinarith [mul_le_mul_of_nonneg_left hc₁ pi_pos.le, mul_pos pi_pos hc]

theorem kernel_cos_near : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < cos (π*x) := by
  have h : Continuous (fun x : ℝ => cos (π*x)) := by fun_prop
  exact (h.continuousAt.eventually (lt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ → E}

def rightAverage (D : ℝ → E) (x : ℝ) := ∫ u, rightKernel x u • D u

theorem rightAverage_zero (D : ℝ → E) : rightAverage D 0 = 0 := by
  simp [rightAverage,rightKernel]

theorem rightAverage_derivative (hm : AEStronglyMeasurable D volume)
    (hi : Integrable (fun u => rightDensity u • D u)) :
    HasDerivAt (rightAverage D) (∫ u, rightDensity u • D u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,rightAverage_zero,sub_zero]
  let A (x u : ℝ) := x⁻¹ • (rightKernel x u • D u)
  have t : Tendsto (fun x => ∫ u, A x u) (𝓝[≠] (0:ℝ)) (𝓝 (∫ u, rightDensity u • D u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => 2 * ‖rightDensity u • D u‖) ?_ ?_ (hi.norm.const_mul 2) ?_
    · filter_upwards [kernel_cos_near] with x hx
      have c : Continuous (rightKernel x) := by
        have cg : Continuous (fun u : ℝ => 2 * (cosh (π*u) + cos (π*x))) := by fun_prop
        exact continuous_const.div cg fun u => by
          change 2 * (cosh (π*u) + cos (π*x)) ≠ 0
          have h := cosh_pos (π*u)
          positivity
      exact (aestronglyMeasurable_const).smul (c.aestronglyMeasurable.smul hm)
    · filter_upwards [kernel_cos_near,self_mem_nhdsWithin] with x hx hn
      exact ae_of_all _ fun u => by
        unfold A
        rw [smul_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_pos (rightDensity_pos u),← mul_assoc]
        exact mul_le_mul_of_nonneg_right (rightKernel_bound hx hn u) (norm_nonneg _)
    · exact ae_of_all _ fun u => by
        have ht := (rightKernel_derivative u).tendsto_slope_zero
        have hz : rightKernel 0 u = 0 := by simp [rightKernel]
        simp only [zero_add,hz,sub_zero,smul_eq_mul] at ht
        simp only [A,smul_smul]
        exact ht.smul tendsto_const_nhds
  simpa only [A,integral_smul,rightAverage] using t

theorem rightAverage_bounded (hm : AEStronglyMeasurable D volume)
    {C : ℝ} (hb : ∀ᵐ u, ‖D u‖ ≤ C) :
    HasDerivAt (rightAverage D) (∫ u, rightDensity u • D u) 0 := by
  apply rightAverage_derivative hm
  refine (rightDensity_integrable.mul_const C).mono'
    (rightDensity_continuous.aestronglyMeasurable.smul hm) ?_
  filter_upwards [hb] with u hu
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rightDensity_pos u)]
  exact mul_le_mul_of_nonneg_left hu (rightDensity_pos u).le

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : ℝ → E} {G : ℝ × ℝ → E} {L : ℝ → E}

def crossSlice (G : ℝ × ℝ → E) (v w : ℝ × ℝ) (t : ℝ) :=
  fderiv ℝ G (t • v) w

theorem crossSlice_derivative (hG : ContDiffAt ℝ 2 G 0) (v w : ℝ × ℝ) :
    HasDerivAt (crossSlice G v w) (fderiv ℝ (fderiv ℝ G) 0 v w) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := hG.fderiv_right (by norm_num)
  have ha : HasDerivAt (fun x : ℝ => x • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have a := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
    (by simp)
  exact (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt 0 a

structure RightVariation (D L : ℝ → E) (G : ℝ × ℝ → E) : Prop where
  smooth : ContDiffAt ℝ 2 G 0
  zero : fderiv ℝ G 0 (1,0) = 0
  value : L 0 = fderiv ℝ G 0 (0,1)
  normal : ∀ᶠ s : ℝ in 𝓝[>] 0, L s = fderiv ℝ G (s,0) (0,1)
  boundary : ∀ᶠ x : ℝ in 𝓝[>] 0, fderiv ℝ G (0,x) (1,0) = rightAverage D x

theorem RightVariation.axis (h : RightVariation D L G)
    (hm : AEStronglyMeasurable D volume)
    (hi : Integrable (fun u => rightDensity u • D u)) :
    HasDerivWithinAt L (∫ u, rightDensity u • D u) (Set.Ioi 0) 0 := by
  have e : crossSlice G (0,1) (1,0) =ᶠ[𝓝[>] 0] rightAverage D := by
    filter_upwards [h.boundary] with x hx
    simpa [crossSlice] using hx
  have h₀ : crossSlice G (0,1) (1,0) 0 = rightAverage D 0 := by
    simp [crossSlice,rightAverage_zero,h.zero]
  have d := (rightAverage_derivative hm hi).hasDerivWithinAt.congr_of_eventuallyEq e h₀
  have b := (crossSlice_derivative h.smooth (0,1) (1,0)).hasDerivWithinAt
    (s := Set.Ioi (0:ℝ))
  have same := (b.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (d.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have a := crossSlice_derivative h.smooth (1,0) (0,1)
  rw [h.smooth.isSymmSndFDerivAt (by simp) (1,0) (0,1),same] at a
  refine a.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [h.normal] with s hs
    simpa [crossSlice] using hs
  · simpa [crossSlice] using h.value

end

section
open Matrix Module BlockDiagMemory Metric
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {d h : ℕ} {X : Fin h → Space d} {F : Type}
  {B : F → ℝ → Space d} {K : F → Set ℝ} {U : F → Space d} {T : Set (Space d)}

theorem constant_boundary_axis {P Z : Space d} (_hP : P.PosDef)
    {f : ℝ → ℝ} {C : ℝ} (mf : AEStronglyMeasurable f volume)
    (bf : ∀ᵐ u, |f u| ≤ C) {L : ℝ → Space d} {G : ℝ × ℝ → Space d}
    (hv : RightVariation
      (fun u => f u • ((turn (anchor P) u)ᴴ * Z * turn (anchor P) u)) L G) :
    HasDerivWithinAt L
      (∫ u, rightDensity u • (f u • ((turn (anchor P) u)ᴴ * Z * turn (anchor P) u)))
      (Set.Ioi 0) 0 := by
  let V (u : ℝ) := (turn (anchor P) u)ᴴ * Z * turn (anchor P) u
  have ct : Continuous (turn (anchor P)) := by
    rw [continuous_iff_continuousAt]
    exact fun u => (hasDerivAt_exp_smul_const (Complex.I • ((1/2:ℝ) • anchor P)) u).continuousAt
  have cv : Continuous V := (ct.star.mul continuous_const).mul ct
  have nv (u) : ‖V u‖ = ‖Z‖ := by
    have hh : (anchor P).IsHermitian := cfc_predicate Real.log P
    have hu := turn_unitary hh u
    have hu' : (turn (anchor P) u)ᴴ ∈ unitary (Space d) := by
      change star (turn (anchor P) u) ∈ unitary (Space d)
      rw [Unitary.mem_iff,star_star]
      exact ⟨(Unitary.mem_iff.mp hu).2,(Unitary.mem_iff.mp hu).1⟩
    unfold V
    rw [CStarRing.norm_mul_mem_unitary _ hu,CStarRing.norm_mem_unitary_mul _ hu']
  have hm := mf.smul cv.aestronglyMeasurable
  apply hv.axis hm
  refine (rightDensity_integrable.mul_const (C * ‖Z‖)).mono'
    (rightDensity_continuous.aestronglyMeasurable.smul hm) ?_
  filter_upwards [bf] with u hu
  change ‖rightDensity u • (f u • V u)‖ ≤ rightDensity u * (C * ‖Z‖)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rightDensity_pos u),nv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    (rightDensity_pos u).le

theorem pulse_boundary_axis {B : ℝ → Space d} {K : Set ℝ}
    {a j : Fin h} {y : ℝ} {D : ContDiffBump y}
    {L : ℝ → Space d} {G : ℝ × ℝ → Space d}
    (hk : IsCompact K) (hb : ContinuousOn B Kᶜ) (hs : tsupport D ⊆ Kᶜ)
    (hv : RightVariation (fun u => D u • siteVector X a j B u) L G) :
    HasDerivWithinAt L (∫ u, D u • (rightDensity u • siteVector X a j B u))
      (Set.Ioi 0) 0 := by
  let H := fun u => D u • siteVector X a j B u
  have c : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ tsupport D
    · have bc := hb.continuousAt (hk.isClosed.isOpen_compl.mem_nhds (hs hu))
      exact D.continuous.continuousAt.smul (site_continuous X a j bc)
    · have e : H =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport D).isOpen_compl.mem_nhds hu] with v hv'
        simp [H,image_eq_zero_of_notMem_tsupport hv']
      exact continuousAt_const.congr e.symm
  have si : HasCompactSupport H := D.hasCompactSupport.smul_right (f' := siteVector X a j B)
  have hi : Integrable (fun u => rightDensity u • H u) :=
    (rightDensity_continuous.smul c).integrable_of_hasCompactSupport
      (si.smul_left (f := rightDensity))
  have der := hv.axis c.aestronglyMeasurable hi
  simpa only [smul_comm (rightDensity _) (D _)] using der

theorem recurrent_poisson_sites [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (hc : ∀ f, IsCompact (K f)) (c : ∀ f, ContinuousOn (B f) (K f)ᶜ)
    (hb : ∀ f, Tendsto (B f) atTop (𝓝 (U f)))
    (hu : ∀ f t, t ∉ K f → (B f t)ᴴ * B f t = 1)
    (hn : ∀ f t, t ∉ K f → ∀ Y ∈ directions X a, (B f t)ᴴ * Y * B f t ∈ directions X a)
    (he : siteExtension X a K B U T) (hs : rowTurns X a ⊆ closure (jumpDirections T)) :
    let p := finrank ℝ (directions X a)
    ∃ (f : F) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i)),
      maximalFamily (siteFamily X a K B) f ∧ siteFamily X a K B f = directions X a ∧
      (∀ i, tsupport (D i) ⊆ (K f)ᶜ) ∧
      Pairwise (fun i j => Disjoint (tsupport (D i)) (tsupport (D j))) ∧
      ∀ (L : Coordinates p → Space d), ContDiffAt ℝ 1 L 0 →
        (∀ᶠ v in 𝓝 (0:Coordinates p), L v - anchor (X a) ∈ directions X a) →
        (∀ i : Fin p, ∃ G : ℝ × ℝ → Space d,
          RightVariation (fun u => D i u • siteVector X a (j i) (B f) u)
            (fun s : ℝ => L (s • (Pi.single i 1 : Coordinates p))) G) →
        ∀ ε : ℝ, 0 < ε → ∃ (r : Coordinates p → directions X a) (t : ℝ),
          ContDiffAt ℝ 1 r 0 ∧ 0 < t ∧ t < min ε 1 ∧
          IsOpen (r '' amplitudeBox p t) ∧
          (∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
            Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u)) ∧
          ∃ z ∈ amplitudeBox p t, ∃ δ > 0, closedBall z δ ⊆ amplitudeBox p t ∧
            IsFaithfulState (gibbs (L z)) ∧ degree (directions X a) (L z) = 2 * exponent X a ∧
            degree (directions X a) (gibbs (L z)) = 2 * exponent X a ∧
            ∃ v : Fin (2 * exponent X a) → Coordinates p,
              LinearIndependent ℝ (fun i =>
                action (fderiv ℝ r z (v i)).val (gibbs (L z))) := by
  intro p
  obtain ⟨f,j,y,D,m,hf',out,dj,chart⟩ :=
    recurrent_boundary_sites hf a hc c hb hu hn he hs rightDensity_pos rightDensity_continuous
  refine ⟨f,j,y,D,m,hf',out,dj,?_⟩
  intro L cl mem axis
  apply chart L cl mem
  intro i
  obtain ⟨G,hG⟩ := axis i
  exact pulse_boundary_axis (hc f) (c f) (out i) hG

end

end LieMemory
