import LieMemorySites

/-! The open slice and site arguments from LieMemory only require a nonempty ambient space. The two trace-one hypotheses used to establish this are replaced by an explicit dimension assumption, so that the construction applies to shorted rows. -/

noncomputable section
namespace OrbitFlags
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory LieMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2500000

variable {d h p : ℕ} {X : Fin h → Space d}
  {F : Type} {B : F → ℝ → Space d} {K : F → Set ℝ} {U : F → Space d} {T : Set (Space d)}

open NormedSpace

theorem block_gibbs_open_rank [NeZero d] (a : Fin h)
    (U : Set (directions X a)) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ w ∈ U, let σ := gibbs (anchor (X a) + w.val)
      IsFaithfulState σ ∧
      degree (directions X a) (anchor (X a) + w.val) = 2 * exponent X a ∧
      degree (directions X a) σ = 2 * exponent X a ∧
      ∃ Y : Fin (2 * exponent X a) → directions X a,
        LinearIndependent ℝ (fun j => action (Y j).val σ) := by
  obtain ⟨⟨z,hz,eq⟩,upper⟩ := logarithmic_peak X a
  obtain ⟨w,hw,bd⟩ := regular_in_open (anchor (X a)) U op ne ⟨z,hz⟩
  have rank : degree (directions X a) (anchor (X a) + w.val) = 2 * exponent X a :=
    Nat.le_antisymm (upper _ w.property) (eq.symm.trans_le bd)
  have hL := slice_hermitian X a w
  have σrank := (gibbs_degree (directions X a) hL).trans rank
  exact ⟨w,hw,gibbs_faithful hL,rank,σrank,independent_orbit σrank⟩

theorem block_positive_rank [NeZero d] (a : Fin h)
    {f : Coordinates p → directions X a} (h : ContDiffAt ℝ 1 f 0)
    {Y : Fin p → directions X a}
    (axis : ∀ j, HasDerivWithinAt (fun s : ℝ => f (s • Pi.single j 1))
      (Y j) (Set.Ioi 0) 0)
    (span : Submodule.span ℝ (Set.range Y) = ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < min ε 1 ∧ IsOpen (f '' amplitudeBox p t) ∧
      (∀ u ∈ amplitudeBox p t, Function.Surjective (fderiv ℝ f u) ∧
        Filter.map f (𝓝 u) = 𝓝 (f u)) ∧
      ∃ x ∈ amplitudeBox p t, ∃ δ > 0, closedBall x δ ⊆ amplitudeBox p t ∧
        let L := anchor (X a) + (f x).val
        let σ := gibbs L
        IsFaithfulState σ ∧ degree (directions X a) L = 2 * exponent X a ∧
        degree (directions X a) σ = 2 * exponent X a ∧
        ∃ v : Fin (2 * exponent X a) → Coordinates p,
          LinearIndependent ℝ (fun i => action (fderiv ℝ f x (v i)).val σ) := by
  obtain ⟨t,ht,lim,all,op,ne⟩ := amplitude_interior h (axes_generate h axis span) he
  obtain ⟨_,⟨x,hx,rfl⟩,state,deg,rank,Z,hZ⟩ := block_gibbs_open_rank (X := X) a _ op ne
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((amplitude_open t).mem_nhds hx)
  choose v hv using fun i => (all x hx).1 (Z i)
  refine ⟨t,ht,lim,op,all,x,hx,δ,hδ,sub,state,deg,rank,v,?_⟩
  simp only [hv]
  exact hZ

theorem block_site_generation [Nonempty F] [NeZero d] (a : Fin h)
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

theorem block_recurrent_boundary_sites [Nonempty F] [NeZero d] (a : Fin h)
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
        (∀ᶠ v in 𝓝 (0:Coordinates p), L v - anchor (X a) ∈ directions X a) →
        (∀ i : Fin p, HasDerivWithinAt (fun s : ℝ => L (s • (Pi.single i 1 : Coordinates p)))
          (∫ u, D i u • (w u • siteVector X a (j i) (B f) u)) (Set.Ioi 0) 0) →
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
  obtain ⟨f,m,eq⟩ := block_site_generation (X := X) a hc hb hu hn he hs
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
  have rep : ∀ᶠ v in 𝓝 (0:Coordinates p), L v = anchor (X a) + (r v).val := by
    filter_upwards [mem] with v hv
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
  obtain ⟨ρ,hρ,good⟩ := Metric.mem_nhds_iff.mp rep
  obtain ⟨t,ht,lt,o,all,z,hz,δ,hδ,cc,k⟩ := block_positive_rank (X := X) a cr der full
    (show 0 < min ρ ε by positivity)
  have l : t < min ε 1 := lt_min ((lt_min_iff.mp (lt_min_iff.mp lt).1).2)
    (lt_min_iff.mp lt).2
  have inside (u) (hu : u ∈ amplitudeBox p t) : L u = anchor (X a) + (r u).val := by
    apply good
    rw [mem_ball_zero_iff,pi_norm_lt_iff hρ]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (hu i).1]
    exact (hu i).2.trans (lt_min_iff.mp (lt_min_iff.mp lt).1).1
  refine ⟨r,t,cr,ht,l,o,fun u hu => ⟨inside u hu,all u hu⟩,z,hz,δ,hδ,cc,?_⟩
  rw [inside z hz]
  exact k

end OrbitFlags

#print axioms OrbitFlags.block_gibbs_open_rank
#print axioms OrbitFlags.block_positive_rank
#print axioms OrbitFlags.block_site_generation
#print axioms OrbitFlags.block_recurrent_boundary_sites
