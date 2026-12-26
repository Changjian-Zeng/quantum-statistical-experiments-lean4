import FullSites

noncomputable section
namespace LieMemory
open Matrix Module Filter Metric Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {d h : ℕ} [NeZero d] {X : Fin h → Space d} {F : Type}
  {B : F → ℝ → Space d} {K : F → Set ℝ} {U : F → Space d} {T : Set (Space d)}

theorem positive_generation [Nonempty F] (a : Fin h)
    (hc : ∀ f, IsCompact (K f)) (hb : ∀ f, Tendsto (B f) atTop (𝓝 (U f)))
    (hu : ∀ f t, t ∉ K f → (B f t)ᴴ * B f t = 1)
    (hn : ∀ f t, t ∉ K f → ∀ Y ∈ directions X a, (B f t)ᴴ * Y * B f t ∈ directions X a)
    (he : siteExtension X a K B U T) (hs : rowTurns X a ⊆ closure (jumpDirections T)) :
    ∃ f, maximalFamily (siteFamily X a K B) f ∧ siteFamily X a K B f = directions X a := by
  obtain ⟨f,m⟩ := choose_maximal (siteFamily X a K B)
  have outside (g : F) : ∀ᶠ t in atTop, t ∉ K g := by
    obtain ⟨r,hr⟩ := (hc g).bddAbove
    filter_upwards [eventually_gt_atTop r] with t ht
    exact fun hk => ht.not_ge (hr hk)
  have lim : (U f)ᴴ * U f = 1 :=
    tendsto_nhds_unique ((hb f).star.mul (hb f))
      (tendsto_const_nhds.congr' ((outside f).mono fun t ht => (hu f t ht).symm))
  have norm (Y) (hy : Y ∈ directions X a) : (U f)ᴴ * Y * U f ∈ directions X a :=
    (directions X a).isClosed_of_finiteDimensional.mem_of_tendsto
      (((hb f).star.mul tendsto_const_nhds).mul (hb f))
      ((outside f).mono fun t ht => hn f t ht Y hy)
  refine ⟨f,m,recurrent_generation X a (fun g _ => hb g) ?_ (site_added he) hs m lim
    (site_reverse lim norm) ?_⟩
  · intro g _ j
    filter_upwards [outside g] with t ht
    exact Submodule.subset_span ⟨j,t,ht,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,t,ht,rfl⟩
    have hh : (anchor (X a)).IsHermitian := cfc_predicate Real.log _
    exact hn f t ht _ (stable_turn hh (stable_action _ _) t _ (stable_includes _ _ ⟨j,rfl⟩))

theorem positive_boundary_sites [Nonempty F] (a : Fin h)
    (hc : ∀ f, IsCompact (K f)) (c : ∀ f, ContinuousOn (B f) (K f)ᶜ)
    (hb : ∀ f, Tendsto (B f) atTop (𝓝 (U f)))
    (hu : ∀ f t, t ∉ K f → (B f t)ᴴ * B f t = 1)
    (hn : ∀ f t, t ∉ K f → ∀ Y ∈ directions X a, (B f t)ᴴ * Y * B f t ∈ directions X a)
    (he : siteExtension X a K B U T) (hs : rowTurns X a ⊆ closure (jumpDirections T))
    {w : ℝ → ℝ} (hw : ∀ u, 0 < w u) (cw : Continuous w) :
    let p := finrank ℝ (directions X a)
    ∃ (f : F) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i)),
      maximalFamily (siteFamily X a K B) f ∧ siteFamily X a K B f = directions X a ∧
      (∀ i, tsupport (D i) ⊆ (K f)ᶜ) ∧
      Pairwise (fun i j => Disjoint (tsupport (D i)) (tsupport (D j))) ∧
      ∀ (L : Coordinates p → Space d), ContDiffAt ℝ 1 L 0 →
        (∀ v, L v - anchor (X a) ∈ directions X a) →
        (∀ i : Fin p, HasDerivWithinAt (fun s : ℝ => L (s • (Pi.single i 1 : Coordinates p)))
          (∫ u, D i u • (w u • siteVector X a (j i) (B f) u)) (Set.Ioi 0) 0) →
        ∀ ε : ℝ, 0 < ε → ∃ (r : Coordinates p → directions X a) (t : ℝ),
          ContDiffAt ℝ 1 r 0 ∧ 0 < t ∧ t < min ε 1 ∧
          IsOpen (r '' amplitudeBox p t) ∧
          (∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
            Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u)) := by
  intro p
  obtain ⟨f,m,eq⟩ := positive_generation a hc hb hu hn he hs
  obtain ⟨j,x,Ω,E,op,out,hx,ce,same,li⟩ := site_representatives (p := p) (hc f) (c f) eq rfl
  obtain ⟨y,D,s,dj,ind⟩ := pulse_bumps (E := fun i u => w u • E i u) op hx
    (fun i => cw.smul (ce i)) (weighted_sites hw li)
  refine ⟨f,j,y,D,m,eq,fun i => (s i).trans out,dj,?_⟩
  intro L cl mem axis ε hε
  let W := directions X a
  obtain ⟨q,e⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let Q := q.toContinuousLinearMap
  have left (z : W) : Q z.val = z := LinearMap.congr_fun e z
  let r := fun v => Q (L v - anchor (X a))
  have cr : ContDiffAt ℝ 1 r 0 :=
    Q.contDiff.contDiffAt.comp 0 (cl.sub contDiffAt_const)
  have rep : ∀ v, L v = anchor (X a) + (r v).val := by
    intro v
    have hv := mem v
    have hz : r v = ⟨L v - anchor (X a),hv⟩ := left ⟨_,hv⟩
    rw [hz]
    change L v = anchor (X a) + (L v - anchor (X a))
    abel
  let Y := fun i => ∫ u, D i u • (w u • E i u)
  have yval (i) : (Y i).val = ∫ u, D i u • (w u • siteVector X a (j i) (B f) u) := by
    have hi : Integrable (fun u => D i u • (w u • E i u)) volume :=
      ((D i).continuous.smul (cw.smul (ce i))).integrable_of_hasCompactSupport
        ((D i).hasCompactSupport.smul_right (f' := fun u => w u • E i u))
    change W.subtypeL (∫ u, D i u • (w u • E i u)) = _
    rw [← W.subtypeL.integral_comp_comm hi]
    congr 1
    funext u
    change D i u • (w u • (E i u).val) = _
    by_cases h : u ∈ tsupport (D i)
    · rw [same i u (s i h)]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have der (i : Fin p) : HasDerivWithinAt (fun t : ℝ => r (t • (Pi.single i 1 : Coordinates p)))
      (Y i) (Set.Ioi 0) 0 := by
    have di := axis i
    rw [← yval i] at di
    have dp := Q.hasFDerivAt.comp_hasDerivWithinAt 0 (di.sub_const (anchor (X a)))
    rw [left] at dp
    exact dp
  have full : Submodule.span ℝ (Set.range Y) = ⊤ :=
    ind.span_eq_top_of_card_eq_finrank' (Fintype.card_fin p)
  obtain ⟨t,ht,lt,all,o,_⟩ := amplitude_interior cr (axes_generate cr der full) hε
  exact ⟨r,t,cr,ht,lt,o,fun u hu => ⟨rep u,all u hu⟩⟩

set_option maxHeartbeats 900000 in
theorem positive_pulse_chart (X : Fin h → Space d) (a : Fin h) :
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
        ∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
          Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u) ∧
          ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,u) ∧
            Q.K = P.K ∪ ⋃ i, tsupport (D i) ∧
            (2:ℂ) • deriv (stripMatrix Q.line.forward) 0 = (r u).val := by
  intro p
  have hh := directions_hermitian X a
  have cl := directions_closed X a
  obtain ⟨P,j,y,D,_,eq,out,dj,chart⟩ := positive_boundary_sites
    (K := fun P : PulseData X a => P.K) (B := openTrace ∘ PulseData.line)
    (U := fun P => continued P.line Complex.I) a PulseData.compact
    (fun P => openTrace_continuous P.compact (pulse_line_off P))
    (fun P => openTrace_top P.compact (pulse_line_off P))
    (fun P _ hu => mem_unitaryGroup_iff'.mp (openTrace_unitary P.compact (pulse_line_off P) hu))
    (fun P => openTrace_action P.compact (pulse_line_off P) hh cl (log_weight_in P.mem P.line_eq))
    (pulse_extension X a) (pulse_jump X a) rightDensity_pos rightDensity_continuous
  obtain ⟨M,hM⟩ := P.bounded
  have hm := pulseLog_measurable X a P.Z j D P.measurable
  have hb := pulseLog_bounded X a P.Z j D hM
  obtain ⟨S,hS,_⟩ := density_family (pulseLog X a P.Z j D) hm
    (pulseLog_hermitian X a P.Z j D P.hermitian) hb
  have oh : ∀ i u, u ∈ tsupport (D i) → P.Z u = 0 :=
    fun i u h => P.outside u (out i h)
  have hv := openTrace_ae P.compact (pulse_line_off P)
  obtain ⟨reg,axes⟩ := actual_axes X a P.Z j D P.measurable hM oh P.line P.line_eq
    (openTrace P.line) (hv.mono fun _ hu ⟨i,hi⟩ => hu (out i hi)) S hS
  have mem (v : Coordinates p) :
      anchor (X a) + doubledField (lineField S) (1,v) - anchor (X a) ∈ directions X a := by
    rw [add_sub_cancel_left]
    exact log_response_mem (pulseLog X a P.Z j D) hm hb hS hh cl
      (pulseLog_mem X a P.Z j D P.mem) _
  refine ⟨P,j,y,D,S,eq,out,dj,hS,reg,mem,?_⟩
  intro ε hε
  obtain ⟨r,t,cr,ht,lt,op,all⟩ := chart _ reg mem axes ε hε
  refine ⟨r,t,cr,ht,lt,op,?_⟩
  intro u hu
  obtain ⟨e,b,m⟩ := all u hu
  obtain ⟨Q,hq,hk⟩ := legal_box P j D out dj (lt_min_iff.mp lt).2 hu
  refine ⟨e,b,m,Q,hq,hk,?_⟩
  have same : Q.line.P = (S (1,u)).P := by
    funext z
    rw [Q.line_eq,hq,hS]
  have hg : stripMatrix Q.line.forward = lineField S (1,u) := by
    funext z
    exact disk_congr (line_forward_agreement _ _ same) _
  rw [hg]
  exact add_left_cancel e

theorem positive_full_sites (_hf : ∀ i, (X i).PosDef) (a : Fin h) :
    ∃ U : Set (directions X a), IsOpen U ∧ U.Nonempty ∧
      ∀ w ∈ U, ∃ P : PulseData X a, (2:ℂ) • deriv (stripMatrix P.line.forward) 0 = w.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,chart⟩ := positive_pulse_chart X a
  obtain ⟨r,t,_,ht,_,op,all⟩ := chart 1 zero_lt_one
  refine ⟨_,op,(amplitude_nonempty ht).image r,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨_,_,_,P,_,_,e⟩ := all u hu
  exact ⟨P,e⟩

end LieMemory
