import LogRange
import EdgeAction

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator
variable {d h : ℕ} {X : Fin h → Space d} {F : Type} {K : F → Set ℝ}
    {T : Set (Space d)}

theorem stable_sites [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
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
  obtain ⟨f,j,y,D,S,m,hf',out,dj,hS,reg,chart⟩ := actual_sites hf a hc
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

end LieMemory
