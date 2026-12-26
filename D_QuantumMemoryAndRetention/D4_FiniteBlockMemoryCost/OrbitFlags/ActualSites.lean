import OffSupport
import DensityResponse
import EdgeAgreement
import PulseLog
import PulseAxis

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator

variable {d h p : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem actual_axes (X : Fin h → Space d) (a : Fin h) (D : ℝ → Space d)
    (j : Fin p → Fin h) {y : Fin p → ℝ} (B : ∀ i, ContDiffBump (y i))
    {C : ℝ} (hm : Measurable D) (hb : ∀ u, ‖D u‖ ≤ C)
    (out : ∀ i u, u ∈ tsupport (B i) → D u = 0)
    (R : LineData d) (hr : ∀ u, R.P u = NormedSpace.exp (D u))
    (V : ℝ → Space d) (hv : ∀ᵐ u : ℝ, (∃ i, u ∈ tsupport (B i)) → edgeForward R u = V u)
    (S : ℝ × Coordinates p → LineData d)
    (hs : ∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a D j B z u)) :
    let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
    ContDiffAt ℝ 1 L 0 ∧ ∀ i : Fin p, HasDerivWithinAt
      (fun s : ℝ => L (s • (Pi.single i 1 : Coordinates p)))
      (∫ u, B i u • (rightDensity u • siteVector X a (j i) V u)) (Set.Ioi 0) 0 := by
  have hm' := pulseLog_measurable X a D j B hm
  have hb' := pulseLog_bounded X a D j B hb
  have ha := (exp_line_response (pulseLog X a D j B) hm' hb' hs).1
  obtain ⟨hc,hd⟩ := pulse_axis (anchor (X a)) _ ha
  refine ⟨hc,fun i => ?_⟩
  have he : (S (1,0)).P = R.P := by
    funext u
    rw [hs,pulseLog_base,hr]
  have hdis : ∀ u, pulseLog X a D j B (0,Pi.single i 1) u = 0 ∨
      pulseLog X a D j B (1,0) u = 0 := by
    rw [pulseLog_base]
    exact pulseLog_disjoint X a D j B i (out i)
  have hdiff := (off_support_response _ hm' hb' hs _ _ hdis).2
  have hag : ∀ᵐ u : ℝ, B i u = 0 ∨ edgeBackward (S (1,0)) u = (V u)ᴴ := by
    filter_upwards [edge_off (S (1,0)) R he,hv] with u hu hvu
    by_cases hz : B i u = 0
    · exact Or.inl hz
    have hdu : D u = 0 := out i u (subset_tsupport _ (show u ∈ Function.support (B i) from hz))
    have hr1 : R.P u = 1 := by rw [hr,hdu,NormedSpace.exp_zero]
    exact Or.inr ((hu hr1).trans (congrArg Matrix.conjTranspose (hvu ⟨i,subset_tsupport _ (show u ∈ Function.support (B i) from hz)⟩)))
  have hi := hd i
  simp_rw [pulseLog_axis] at hdiff
  rw [hdiff, site_integral X a (j i) V _ (B i) hag] at hi
  exact hi

variable {F : Type} {B : F → ℝ → Space d} {K : F → Set ℝ}
    {U : F → Space d} {T : Set (Space d)}

theorem actual_sites [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (hc : ∀ f, IsCompact (K f)) (c : ∀ f, ContinuousOn (B f) (K f)ᶜ)
    (hb : ∀ f, Tendsto (B f) atTop (𝓝 (U f)))
    (hu : ∀ f t, t ∉ K f → (B f t)ᴴ * B f t = 1)
    (hn : ∀ f t, t ∉ K f → ∀ Y ∈ directions X a, (B f t)ᴴ * Y * B f t ∈ directions X a)
    (he : siteExtension X a K B U T) (hs : rowTurns X a ⊆ closure (jumpDirections T))
    (Z : F → ℝ → Space d) (R : F → LineData d)
    (hm : ∀ f, Measurable (Z f)) (hh : ∀ f u, (Z f u).IsHermitian)
    (hz : ∀ f, ∃ M : ℝ, ∀ u, ‖Z f u‖ ≤ M)
    (hout : ∀ f u, u ∉ K f → Z f u = 0)
    (hr : ∀ f u, (R f).P u = NormedSpace.exp (Z f u))
    (hv : ∀ f, ∀ᵐ u : ℝ, u ∉ K f → edgeForward (R f) u = B f u) :
    let p := finrank ℝ (directions X a)
    ∃ (f : F) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d),
      maximalFamily (siteFamily X a K B) f ∧ siteFamily X a K B f = directions X a ∧
      (∀ i, tsupport (D i) ⊆ (K f)ᶜ) ∧
      Pairwise (fun i j => Disjoint (tsupport (D i)) (tsupport (D j))) ∧
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a (Z f) j D z u)) ∧
      let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
      ContDiffAt ℝ 1 L 0 ∧
      ((∀ᶠ v in 𝓝 (0:Coordinates p), L v - anchor (X a) ∈ directions X a) →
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
                action (fderiv ℝ r z (v i)).val (gibbs (L z)))) := by
  intro p
  obtain ⟨f,j,y,D,m,hf',out,dj,chart⟩ :=
    recurrent_boundary_sites hf a hc c hb hu hn he hs rightDensity_pos rightDensity_continuous
  obtain ⟨M,hM⟩ := hz f
  obtain ⟨S,hS,_⟩ := density_family (pulseLog X a (Z f) j D)
    (pulseLog_measurable X a (Z f) j D (hm f))
    (pulseLog_hermitian X a (Z f) j D (hh f))
    (pulseLog_bounded X a (Z f) j D hM)
  have oh : ∀ i u, u ∈ tsupport (D i) → Z f u = 0 :=
    fun i u h => hout f u (out i h)
  obtain ⟨reg,axes⟩ := actual_axes X a (Z f) j D (hm f) hM oh (R f) (hr f)
    (B f) ((hv f).mono fun _ hu ⟨i,hi⟩ => hu (out i hi)) S hS
  exact ⟨f,j,y,D,S,m,hf',out,dj,hS,reg,fun mem => chart _ reg mem axes⟩

end LieMemory
