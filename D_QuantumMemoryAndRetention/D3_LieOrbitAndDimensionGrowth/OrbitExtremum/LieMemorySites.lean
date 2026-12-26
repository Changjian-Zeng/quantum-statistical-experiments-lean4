import OrbitAssembly

noncomputable section
namespace LieMemory
open Matrix Module BlockDiagMemory Filter Metric Topology
open scoped Matrix.Norms.L2Operator
variable {d h : ℕ} {X : Fin h → Space d} {a : Fin h} {F : Type}
  {B : F → ℝ → Space d} {K : F → Set ℝ} {U : F → Space d} {T : Set (Space d)}

open NormedSpace
variable {W : Submodule ℝ (Space d)}

theorem site_exp_apply (L : Space d →L[ℝ] Space d) (Y : Space d) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((L^n) Y)) (exp L Y) := by
  have e := (ContinuousLinearMap.apply ℝ (Space d) Y).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) L)
  simpa only [ContinuousLinearMap.apply_apply,_root_.smul_apply] using e

theorem site_exp_stable (L : Space d →L[ℝ] Space d)
    (hL : ∀ Y ∈ W, L Y ∈ W) (Y : Space d) (hY : Y ∈ W) :
    exp L Y ∈ W := by
  have h (n : ℕ) : (L^n) Y ∈ W := by
    induction n with
    | zero => rw [pow_zero]; exact hY
    | succ n ih => rw [pow_succ']; exact hL _ ih
  exact (site_exp_apply L Y).mem (s := W) W.isClosed_of_finiteDimensional
    (fun n => W.smul_mem _ (h n))

theorem site_exp_sum {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {L R : A} (hc : Commute L R) : exp (L+R) = exp L * exp R :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

theorem site_conjugation (Z Y : Space d)
    (hZ : ∀ V ∈ W, (-Z) * V + V * Z ∈ W) (hY : Y ∈ W) :
    exp (-Z) * Y * exp Z ∈ W := by
  let L := ContinuousLinearMap.mul ℝ (Space d) (-Z)
  let R := (ContinuousLinearMap.mul ℝ (Space d)).flip Z
  have hr (n : ℕ) : (R^n) Y = Y * Z^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ]
      change (R^n) Y * Z = _
      rw [ih,Matrix.mul_assoc]
  have hl (V : Space d) (n : ℕ) : (L^n) V = (-Z)^n * V := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change -Z * (L^n) V = _
      rw [ih,Matrix.mul_assoc]
  have er : exp R Y = Y * exp Z := by
    apply (site_exp_apply R Y).unique
    simpa only [hr,Matrix.mul_smul] using (exp_series_hasSum_exp' (𝕂 := ℝ) Z).mul_left Y
  have el (V : Space d) : exp L V = exp (-Z) * V := by
    apply (site_exp_apply L V).unique
    simpa only [hl,Matrix.smul_mul] using (exp_series_hasSum_exp' (𝕂 := ℝ) (-Z)).mul_right V
  have hc : Commute L R := by
    apply ContinuousLinearMap.ext
    intro V
    exact (Matrix.mul_assoc (-Z) V Z).symm
  have hm := site_exp_stable (L+R) hZ Y hY
  have hsum : exp (L+R) = exp L * exp R := site_exp_sum hc
  rw [hsum] at hm
  change exp L (exp R Y) ∈ W at hm
  rw [el,er,← Matrix.mul_assoc] at hm
  exact hm

theorem stable_turn {H : Space d} (hh : H.IsHermitian) (hs : Stable H W)
    (t : ℝ) (Y : Space d) (hy : Y ∈ W) : (turn H t)ᴴ * Y * turn H t ∈ W := by
  unfold turn
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,conjTranspose_smul,
    conjTranspose_smul,hh.eq,star_trivial t,star_trivial (1/2:ℝ),
    Complex.star_def,Complex.conj_I,neg_smul,smul_neg]
  refine site_conjugation _ _ ?_ hy
  intro V hv
  have h := W.smul_mem t (W.smul_mem (1/2:ℝ) (hs V hv))
  change t • ((1/2:ℝ) • (Complex.I • (H*V - V*H))) ∈ W at h
  rw [smul_comm (1/2:ℝ) Complex.I] at h
  rw [Matrix.neg_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,neg_add_eq_sub,← smul_sub,
    ← smul_sub,← smul_sub,← neg_sub,smul_neg,smul_neg,smul_neg]
  exact W.neg_mem h

def siteVector (X : Fin h → Space d) (a j : Fin h) (B : ℝ → Space d) (x : ℝ) :=
  let A := turn (anchor (X a)) x
  (B x)ᴴ * (Aᴴ * direction (X a) (X j) * A) * B x

def siteSet (X : Fin h → Space d) (a : Fin h) (K : Set ℝ) (B : ℝ → Space d) :=
  {Y | ∃ (j : Fin h) (x : ℝ), x ∉ K ∧ Y = siteVector X a j B x}

def siteFamily (X : Fin h → Space d) (a : Fin h) (K : F → Set ℝ) (B : F → ℝ → Space d)
    (f : F) := Submodule.span ℝ (siteSet X a (K f) (B f))

theorem site_basis (X : Fin h → Space d) (a : Fin h) (K : Set ℝ) (B : ℝ → Space d) (p : ℕ)
    (dim : p = finrank ℝ (Submodule.span ℝ (siteSet X a K B))) :
    ∃ (j : Fin p → Fin h) (x : Fin p → ℝ), (∀ i, x i ∉ K) ∧
      LinearIndependent ℝ (fun i => siteVector X a (j i) B (x i)) := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent ℝ (siteSet X a K B)
  have := li.finite
  let := Fintype.ofFinite s
  have card : Fintype.card s = p := by
    rw [← finrank_span_eq_card li,Subtype.range_val,sp,dim]
  let e : Fin p ≃ s := Fintype.equivOfCardEq ((Fintype.card_fin _).trans card.symm)
  have val (i : Fin p) : ∃ j x, x ∉ K ∧ (e i).val = siteVector X a j B x :=
    sub (e i).property
  choose j x hx h using val
  refine ⟨j,x,hx,?_⟩
  have hi : LinearIndependent ℝ (fun i => (e i).val) := li.comp e e.injective
  simpa only [h] using hi

def siteExtension (X : Fin h → Space d) (a : Fin h)
    (K : F → Set ℝ) (B : F → ℝ → Space d) (U : F → Space d) (T : Set (Space d)) :=
  ∀ f, maximalFamily (siteFamily X a K B) f → ∀ A ∈ T, ∃ g : ℕ → F,
    Tendsto (U ∘ g) atTop (𝓝 (A * U f)) ∧
    ∀ x ∉ K f, (∀ᶠ n in atTop, x ∉ K (g n)) ∧
      Tendsto (fun n => B (g n) x) atTop (𝓝 (B f x))

theorem site_added (h : siteExtension X a K B U T) :
    AddedLimit T (siteFamily X a K B) U := by
  classical
  intro f hf A ha
  obtain ⟨g,t,prev⟩ := h f hf A ha
  obtain ⟨j,x,hx,li⟩ := site_basis X a (K f) (B f) _ rfl
  refine ⟨g,⟨fun n => hf (g n),fun i => siteVector X a (j i) (B f) (x i),li,fun i => Submodule.subset_span ⟨j i,x i,hx i,rfl⟩,
    fun n i => if x i ∈ K (g n) then 0 else siteVector X a (j i) (B (g n)) (x i),?_,?_⟩,t⟩
  · intro n i
    change (if x i ∈ K (g n) then 0 else siteVector X a (j i) (B (g n)) (x i)) ∈
      Submodule.span ℝ (siteSet X a (K (g n)) (B (g n)))
    split
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j i,x i,by assumption,rfl⟩
  · intro i
    obtain ⟨hk,hb⟩ := prev (x i) (hx i)
    let R := turn (anchor (X a)) (x i)
    exact ((hb.star.mul (tendsto_const_nhds (x := Rᴴ * direction (X a) (X (j i)) * R))).mul hb).congr'
      (hk.mono fun n hn => (ite_eq_right hn).symm)

theorem site_reverse {P : Space d} (hu : Pᴴ * P = 1)
    (hn : ∀ Y ∈ W, Pᴴ * Y * P ∈ W) (Y : Space d) (hy : Y ∈ W) :
    P * Y * Pᴴ ∈ W := by
  have hr : P * Pᴴ = 1 := mul_eq_one_comm.mp hu
  let L : W →ₗ[ℝ] W :=
    { toFun := fun X => ⟨Pᴴ * X.val * P,hn X.val X.property⟩
      map_add' := by
        intro X Z
        apply Subtype.ext
        change Pᴴ * (X.val + Z.val) * P = Pᴴ * X.val * P + Pᴴ * Z.val * P
        rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro r X
        apply Subtype.ext
        change Pᴴ * (r • X.val) * P = r • (Pᴴ * X.val * P)
        rw [Matrix.mul_smul,Matrix.smul_mul] }
  have hk (X : W) : P * (L X).val * Pᴴ = X.val := by
    change P * (Pᴴ * X.val * P) * Pᴴ = X.val
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,hr,Matrix.mul_one]
  have hi : Function.Injective L := by
    intro X Z hx
    apply Subtype.ext
    rw [← hk X,← hk Z,hx]
  obtain ⟨Z,hz⟩ := LinearMap.surjective_of_injective hi ⟨Y,hy⟩
  have e := hk Z
  rw [hz] at e
  rw [show P * Y * Pᴴ = Z.val from e]
  exact Z.property

theorem site_generation [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (hc : ∀ f, IsCompact (K f)) (hb : ∀ f, Tendsto (B f) atTop (𝓝 (U f)))
    (hu : ∀ f t, t ∉ K f → (B f t)ᴴ * B f t = 1)
    (hn : ∀ f t, t ∉ K f → ∀ Y ∈ directions X a, (B f t)ᴴ * Y * B f t ∈ directions X a)
    (he : siteExtension X a K B U T) (hs : rowTurns X a ⊆ closure (jumpDirections T)) :
    ∃ f, maximalFamily (siteFamily X a K B) f ∧ siteFamily X a K B f = directions X a := by
  have : NeZero d := by
    constructor
    intro hd
    have h := (hf a).2
    subst d
    simp [Matrix.trace] at h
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

theorem site_continuous {B : ℝ → Space d} (X : Fin h → Space d) (a j : Fin h)
    {x : ℝ} (c : ContinuousAt B x) : ContinuousAt (siteVector X a j B) x := by
  have t : ContinuousAt (turn (anchor (X a))) x :=
    (hasDerivAt_exp_smul_const (Complex.I • ((1/2:ℝ) • anchor (X a))) x).continuousAt
  exact (c.star.mul ((t.star.mul continuousAt_const).mul t)).mul c

theorem site_representatives {f : F} {p : ℕ}
    (hc : IsCompact (K f)) (c : ContinuousOn (B f) (K f)ᶜ)
    (he : siteFamily X a K B f = directions X a) (dim : p = finrank ℝ (directions X a)) :
    ∃ (j : Fin p → Fin h) (x : Fin p → ℝ) (Ω : Set ℝ) (E : Fin p → ℝ → directions X a),
      IsOpen Ω ∧ Ω ⊆ (K f)ᶜ ∧ (∀ i, x i ∈ Ω) ∧ (∀ i, Continuous (E i)) ∧
      (∀ i, ∀ t ∈ Ω, (E i t).val = siteVector X a (j i) (B f) t) ∧
      LinearIndependent ℝ (fun i => E i (x i)) := by
  obtain ⟨j,x,hx,li⟩ := site_basis X a (K f) (B f) p (by rw [dim,← he]; rfl)
  have dis : Disjoint (K f) (Set.range x) := by
    rw [Set.disjoint_left]
    rintro _ ht ⟨i,rfl⟩
    exact hx i ht
  obtain ⟨g,hk,hs,_⟩ := exists_continuous_zero_one_of_isClosed hc.isClosed
    (Set.finite_range x).isClosed dis
  let Ω := {t | (2/3:ℝ) < g t}
  have op : IsOpen Ω := isOpen_lt continuous_const g.continuous
  have out : Ω ⊆ (K f)ᶜ := by
    intro t ht h
    have h0 : g t = 0 := hk h
    exact (show (2/3:ℝ) < g t from ht).not_ge (by rw [h0]; norm_num)
  have mem (i) : x i ∈ Ω := by
    have h1 : g (x i) = 1 := hs (Set.mem_range_self _)
    change 2/3 < g (x i)
    rw [h1]
    norm_num
  let m := fun t => max 0 (min 1 (3 * g t - 1))
  have cm : Continuous m := by unfold m; fun_prop
  have zero (t) (ht : t ∈ K f) : ∀ᶠ u in 𝓝 t, m u = 0 := by
    have h0 : g t = 0 := hk ht
    have hlt : g t < 1/3 := by rw [h0]; norm_num
    filter_upwards [g.continuous.continuousAt.eventually (gt_mem_nhds hlt)] with u hu
    exact max_eq_left ((min_le_right _ _).trans (by change g u < 1/3 at hu; linarith))
  let D := fun i t => m t • siteVector X a (j i) (B f) t
  have cd (i) : Continuous (D i) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h : t ∈ K f
    · apply (continuousAt_const (y := (0 : Space d))).congr
      filter_upwards [zero t h] with u hu
      simp [D,hu]
    exact cm.continuousAt.smul (site_continuous X a (j i)
      (c.continuousAt (hc.isClosed.isOpen_compl.mem_nhds h)))
  have dmem (i t) : D i t ∈ directions X a := by
    by_cases h : t ∈ K f
    · simp [D,(zero t h).self_of_nhds]
    rw [← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j i,t,h,rfl⟩)
  let E := fun i t => (⟨D i t,dmem i t⟩ : directions X a)
  have same (i t) (ht : t ∈ Ω) : (E i t).val = siteVector X a (j i) (B f) t := by
    change (2/3:ℝ) < g t at ht
    have h1 : m t = 1 := by
      unfold m
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    change D i t = _
    simp [D,h1]
  refine ⟨j,x,Ω,E,op,out,mem,fun i => (cd i).subtype_mk _,same,?_⟩
  apply LinearIndependent.of_comp (directions X a).subtype
  change LinearIndependent ℝ (fun i => (E i (x i)).val)
  simpa only [fun i => same i (x i) (mem i)] using li

theorem recurrent_sites [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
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
      ∀ (L : Coordinates p → Space d) (G : Fin p → Coordinates p → ℝ → directions X a),
        (∀ i, Continuous (G i).uncurry) →
        (∀ i, ∀ u ∈ tsupport (D i), (G i 0 u).val = siteVector X a (j i) (B f) u) →
        L 0 - anchor (X a) ∈ directions X a →
        (∀ᶠ v in 𝓝 (0:Coordinates p), HasFDerivAt L
          ((directions X a).subtypeL.comp (tangent (impulse D w G v))) v) →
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
  obtain ⟨f,m,eq⟩ := site_generation hf a hc hb hu hn he hs
  obtain ⟨j,x,Ω,E,op,out,hx,ce,same,li⟩ := site_representatives (p := p) (hc f) (c f) eq rfl
  obtain ⟨y,D,s,dj,chart⟩ := pulse_chart hf a rfl op hx ce li hw cw
  refine ⟨f,j,y,D,m,eq,fun i => (s i).trans out,dj,?_⟩
  intro L G cg g l dv
  let H := fun i v u => G i v u - G i 0 u + E i u
  have ch (i) : Continuous (H i).uncurry := by
    have a : Continuous (fun z : Coordinates p × ℝ => G i 0 z.2) :=
      (cg i).comp (continuous_const.prodMk continuous_snd)
    exact ((cg i).sub a).add ((ce i).comp continuous_snd)
  have init (i) : H i 0 = E i := by funext u; simp [H]
  have sameI (v) : impulse D w H v = impulse D w G v := by
    funext i
    unfold impulse
    congr 1
    funext u
    by_cases h : u ∈ tsupport (D i)
    · have h0 : G i 0 u = E i u := Subtype.ext ((g i u h).trans (same i u (s i h)).symm)
      simp [H,h0]
    · simp [image_eq_zero_of_notMem_tsupport h]
  refine chart L H ch init l ?_
  simpa only [sameI] using dv

open MeasureTheory

theorem recurrent_boundary_sites [Nonempty F] (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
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
  obtain ⟨f,m,eq⟩ := site_generation hf a hc hb hu hn he hs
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
  obtain ⟨t,ht,lt,o,all,z,hz,δ,hδ,cc,k⟩ := positive_rank hf a cr der full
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

end LieMemory
