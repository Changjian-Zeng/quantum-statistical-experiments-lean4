import OrbitDirections
import FullSites

/-! Selection of pulse sites for a common block of arbitrary positive trace. -/

noncomputable section
namespace OrbitFlags
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory LieMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2500000

variable {d h : ℕ} {X : Fin h → Space d}
  {F : Type} {B : F → ℝ → Space d} {K : F → Set ℝ} {U : F → Space d} {T : Set (Space d)}

theorem block_actual_sites [Nonempty F] [NeZero d] (a : Fin h)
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
    block_recurrent_boundary_sites (X := X) a hc c hb hu hn he hs rightDensity_pos rightDensity_continuous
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

theorem block_stable_sites [Nonempty F] [NeZero d] (a : Fin h)
    (hc : ∀ f, IsCompact (K f))
    (Z : F → ℝ → Space d) (R : F → LineData d)
    (hm : ∀ f, Measurable (Z f)) (hd : ∀ f u, Z f u ∈ directions X a)
    (hz : ∀ f, ∃ M : ℝ, ∀ u, ‖Z f u‖ ≤ M)
    (hout : ∀ f u, u ∉ K f → Z f u = 0)
    (hr : ∀ f u, (R f).P u = NormedSpace.exp (Z f u))
    (he : siteExtension X a K (openTrace ∘ R) (fun f => continued (R f) Complex.I) T)
    (hs : rowTurns X a ⊆ closure (jumpDirections T)) :
    let p := finrank ℝ (directions X a)
    ∃ (f : F) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d),
      maximalFamily (siteFamily X a K (openTrace ∘ R)) f ∧
      siteFamily X a K (openTrace ∘ R) f = directions X a ∧
      (∀ i, tsupport (D i) ⊆ (K f)ᶜ) ∧
      Pairwise (fun i j => Disjoint (tsupport (D i)) (tsupport (D j))) ∧
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a (Z f) j D z u)) ∧
      let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
      ContDiffAt ℝ 1 L 0 ∧
      (∀ v, L v - anchor (X a) ∈ directions X a) ∧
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
  have h1 (f) (u) (hu : u ∉ K f) : (R f).P u = 1 := by
    rw [hr,hout f u hu,NormedSpace.exp_zero]
  have hh := directions_hermitian X a
  have cl := directions_closed X a
  obtain ⟨f,j,y,D,S,m,hf',out,dj,hS,reg,chart⟩ := block_actual_sites (X := X) a hc
    (fun f => openTrace_continuous (hc f) (h1 f)) (fun f => openTrace_top (hc f) (h1 f))
    (fun f _ hu => mem_unitaryGroup_iff'.mp (openTrace_unitary (hc f) (h1 f) hu))
    (fun f => openTrace_action (hc f) (h1 f) hh cl (log_weight_in (hd f) (hr f)))
    he hs Z R hm (fun f u => hh (hd f u)) hz hout hr
    (fun f => openTrace_ae (hc f) (h1 f))
  obtain ⟨M,hM⟩ := hz f
  have mem (v : Coordinates p) :
      anchor (X a) + doubledField (lineField S) (1,v) - anchor (X a) ∈ directions X a := by
    rw [add_sub_cancel_left]
    exact log_response_mem (pulseLog X a (Z f) j D)
      (pulseLog_measurable X a (Z f) j D (hm f)) (pulseLog_bounded X a (Z f) j D hM)
      hS hh cl (pulseLog_mem X a (Z f) j D (hd f)) _
  exact ⟨f,j,y,D,S,m,hf',out,dj,hS,reg,mem,chart (Eventually.of_forall mem)⟩

theorem block_full_sites [NeZero d] (a : Fin h) :
    let p := finrank ℝ (directions X a)
    ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d),
      siteFamily X a (fun Q : PulseData X a => Q.K) (openTrace ∘ PulseData.line) P = directions X a ∧
      (∀ i, tsupport (D i) ⊆ P.Kᶜ) ∧
      Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))) ∧
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
      let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
      ContDiffAt ℝ 1 L 0 ∧
      (∀ v, L v - anchor (X a) ∈ directions X a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (r : Coordinates p → directions X a) (t : ℝ),
        ContDiffAt ℝ 1 r 0 ∧ 0 < t ∧ t < min ε 1 ∧
        IsOpen (r '' amplitudeBox p t) ∧
        (∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
          Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u) ∧
          ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,u) ∧
            Q.K = P.K ∪ ⋃ i, tsupport (D i)) ∧
        ∃ z ∈ amplitudeBox p t, ∃ δ > 0, closedBall z δ ⊆ amplitudeBox p t ∧
          IsFaithfulState (gibbs (L z)) ∧ degree (directions X a) (L z) = 2 * exponent X a ∧
          degree (directions X a) (gibbs (L z)) = 2 * exponent X a ∧
          ∃ v : Fin (2 * exponent X a) → Coordinates p,
            LinearIndependent ℝ (fun i =>
              action (fderiv ℝ r z (v i)).val (gibbs (L z))) := by
  intro p
  obtain ⟨P,j,y,D,S,_,eq,out,dj,hs,reg,mem,chart⟩ :=
    block_stable_sites (K := fun P : PulseData X a => P.K) (X := X) a PulseData.compact
      PulseData.Z PulseData.line PulseData.measurable PulseData.mem PulseData.bounded
      PulseData.outside PulseData.line_eq (pulse_extension X a) (pulse_jump X a)
  refine ⟨P,j,y,D,S,eq,out,dj,hs,reg,mem,?_⟩
  intro ε hε
  obtain ⟨r,t,cr,ht,lt,op,all,res⟩ := chart ε hε
  refine ⟨r,t,cr,ht,lt,op,?_,res⟩
  intro u hu
  obtain ⟨e,b,m⟩ := all u hu
  exact ⟨e,b,m,legal_box P j D out dj (lt_min_iff.mp lt).2 hu⟩

end OrbitFlags

#print axioms OrbitFlags.block_actual_sites
#print axioms OrbitFlags.block_stable_sites
#print axioms OrbitFlags.block_full_sites
