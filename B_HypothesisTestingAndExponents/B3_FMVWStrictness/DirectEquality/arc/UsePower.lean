import PowerTests

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {S T D : Set (Space d)} {X Y Z C : Space d}

def scoresOn (S D : Set (Space d)) (r : ℝ) : Set ℝ :=
  {a | ∃ G ∈ D, ∃ M ∈ S, a ∈ openValues G M r}

theorem scoresOn_exact (hs : StateFamily S) (ht : StateFamily T)
    (cs : IsCompact S) (ct : IsCompact T) (lo : T ⊆ D) (hi : D ⊆ bareRegion T)
    (r : ℝ) (top : ∃ G ∈ T, sSup (oneRates S T r) = strongRate S {G} r) :
    IsLUB (scoresOn S D r) (sSup (oneRates S T r)) := by
  obtain ⟨G,hg,e⟩ := top
  constructor
  · rintro a ⟨U,u,V,v,h⟩
    exact (family_supremum hs ht cs ct r).1 ⟨U,hi u,V,v,h⟩
  intro b ub
  obtain ⟨M,hm,f⟩ := Positive.hardest_single hs (pos_of_bare (hi (lo hg))) cs r
  rw [e,f]
  exact (open_rate (ht.2 G hg).1 (bare_le_one ht (hi (lo hg))) (hs.2 M hm) r).2
    (fun a h => ub ⟨G,lo hg,M,hm,h⟩)

theorem scoresOn_pair (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (lo : {B,C} ⊆ D) (hi : D ⊆ bareRegion {B,C}) (r : ℝ)
    (criterion : overlapDim B C ≤ 1 ∨ (∀ G ∈ bareRegion {B,C}, G ≤ B ∨ G ≤ C)) :
    sSup (scoresOn S D r) = sSup (familyValues openValues S {B,C} r) := by
  have ct := ((finite_singleton C).insert B).isCompact
  have u : B ∈ ({B,C} : Set (Space d)) := by simp
  have v : C ∈ ({B,C} : Set (Space d)) := by simp
  have k : sSup (oneRates S {B,C} r) = max (strongRate S {B} r) (strongRate S {C} r) := by
    rw [← family_value_eq hs ht cs ct]
    rcases criterion with l|l
    · rw [meet_tight hs cs ht l,(strict_infimum hs ht r).2.2.1,
        meet_family hs cs (ht.2 B u).1 (ht.2 C v).1 l]
    exact pair_supremum hs cs ht l r
  rw [family_value_eq hs ht cs ct]
  obtain ⟨M,hm⟩ := hs.1
  have ne : (scoresOn S D r).Nonempty := ⟨0,B,lo u,M,hm,Or.inl rfl⟩
  refine IsLUB.csSup_eq ?_ ne
  apply scoresOn_exact hs ht cs ct lo hi
  rw [k]
  rcases le_total (strongRate S {B} r) (strongRate S {C} r) with w|w
  · exact ⟨C,v,max_eq_right w⟩
  exact ⟨B,u,max_eq_left w⟩

/-- The input labels can be retained with arbitrary depth of positive block
operations, positive Löwner decreases. -/
inductive BlockGenerated (T : Set (Space d)) : Space d → Prop where
  | label {X : Space d} (k : X ∈ T) : BlockGenerated T X
  | down {X Z : Space d} (x : BlockGenerated T X) (p : Z.PosSemidef) (z : Z ≤ X) : BlockGenerated T Z
  | cross {X Y Z : Space d} (x : BlockGenerated T X) (y : BlockGenerated T Y) (p : Z.PosSemidef)
      (k : (fromBlocks X Z Z Y).PosSemidef) : BlockGenerated T Z

theorem chain_sub (ht : StateFamily T) : {Y | BlockGenerated T Y} ⊆ bareRegion T := by
  intro Z hZ
  change BlockGenerated T Z at hZ
  induction hZ with
  | label k => exact bare_member ht k
  | down _ p z i =>
    refine ⟨p,?_⟩
    intro n f hf
    obtain ⟨u,hu⟩ := i.2 n f hf
    exact ⟨u,(hf.order p i.1 z).trans hu⟩
  | cross _ _ p k i j => exact bare_mid_blocks i j p k

theorem short_scores {D : Set (Space 4)} (lo : {shortP,shortQ} ⊆ D)
    (hi : D ⊆ bareRegion {shortP,shortQ}) (r : ℝ) :
    sSup (scoresOn {shortRho} D r) = shortOld r :=
  scoresOn_pair short_source isCompact_singleton short_states lo hi r
    (Or.inr (fun G hG => ((short_bare G).mp hG).2))

theorem short_scores_gap {D : Set (Space 4)} (lo : {shortP,shortQ} ⊆ D)
    (hi : D ⊆ bareRegion {shortP,shortQ}) (r : ℝ) :
    sSup (scoresOn {shortRho} D r) < sInf (strictCosts {shortRho} {shortP,shortQ} r) ↔
      r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) := by
  rw [short_scores lo hi]
  exact short_exact_gap r

theorem short_generated (r : ℝ) :
    sSup (scoresOn {shortRho} {Y | BlockGenerated {shortP,shortQ} Y} r) < shortNew r ↔
      r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) :=
  short_scores_gap (fun _ k => BlockGenerated.label k) (chain_sub short_states) r

theorem short_two_uniform {r : ℝ} (hr : r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2)) :
    ∃ Y ∈ flatStates 4, Y ≠ shortRho ∧ supportProj Y = shortJ ∧ supportProj shortRho = shortJ ∧
    ∀ D : Set (Space 4), {shortP,shortQ} ⊆ D → D ⊆ bareRegion {shortP,shortQ} →
      sSup (scoresOn {shortRho,Y} D r) + (shortNew r-shortOld r)/2 ≤
        sInf (strictCosts {shortRho,Y} {shortP,shortQ} r) ∧
      sSup (scoresOn {shortRho,Y} D r) < sInf (strictCosts {shortRho,Y} {shortP,shortQ} r) := by
  obtain ⟨Y,hY,u,v,w,z⟩ := short_two hr
  refine ⟨Y,hY,u,v,w,?_⟩
  intro D lo hi
  have hs : StateFamily {shortRho,Y} := by
    refine ⟨⟨shortRho,by simp⟩,?_⟩
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact shortRho_flat
    exact hY
  rw [scoresOn_pair hs ((finite_singleton _).insert _).isCompact short_states lo hi r
    (Or.inr (fun G hG => ((short_bare G).mp hG).2))]
  exact z

theorem interval_fill {V : Set ℝ} (cl : IsClosed V) (l : 0 ∈ V) (u : 1 ∈ V)
    (mid : ∀ a ∈ V, ∀ b ∈ V, (a+b)/2 ∈ V) : Icc (0:ℝ) 1 ⊆ V := by
  intro t ht
  obtain ⟨a,⟨ax,ha⟩,top⟩ :=
    (isCompact_Icc.inter_right cl).exists_isGreatest ⟨0,⟨le_rfl,ht.1⟩,l⟩
  obtain ⟨b,⟨bx,hb⟩,bot⟩ :=
    (isCompact_Icc.inter_right cl).exists_isLeast ⟨1,⟨ht.2,le_rfl⟩,u⟩
  have m := mid a ha b hb
  by_contra no
  have at' : a < t := ax.2.lt_of_ne (by rintro rfl; exact no ha)
  have tb : t < b := bx.1.lt_of_ne (by rintro rfl; exact no hb)
  rcases le_total ((a+b)/2) t with f|f
  · have k := top (show (a+b)/2 ∈ Icc 0 t ∩ V from ⟨⟨by linarith [ax.1],f⟩,m⟩)
    linarith
  have k := bot (show (a+b)/2 ∈ Icc t 1 ∩ V from ⟨⟨f,by linarith [bx.2]⟩,m⟩)
  linarith

def powerArc (A B : Space d) (s : ℝ) := A * matPosRpow B s * Aᴴ

theorem arc_continuous (A : Space d) (pb : B.PosSemidef) : Continuous (powerArc A B) := by
  let U : Space d := pb.isHermitian.eigenvectorUnitary
  let v := pb.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pb.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pb.isHermitian.eigenvectorUnitary
  have hd : B = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := isHermitian_spectral_eq pb.isHermitian
  have k : Continuous (fun s : ℝ => matPosRpow B s) := by
    simp only [matPosRpow_eq_of_unitary_diag pb.isHermitian hu hv v hd]
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    apply continuous_matrix
    intro i j
    by_cases a : i = j
    · subst j
      simp only [diagonal_apply_eq]
      by_cases h : 0 < v i
      · simp only [ite_eq_left h]
        fun_prop (disch := positivity)
      simp only [ite_eq_right h]
      exact continuous_const
    simp only [diagonal_apply_ne _ a]
    exact continuous_const
  exact (continuous_const.mul k).mul continuous_const

theorem arc_cross (A : Space d) (pb : B.PosSemidef) (s t : ℝ) :
    (A * matPosRpow B (s/2)) * (A * matPosRpow B (t/2))ᴴ =
      powerArc A B ((s+t)/2) := by
  rw [powerArc,conjTranspose_mul,(isPSD_matPosRpow pb.isHermitian _).1.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc A,matPosRpow_mul_matPosRpow pb.isHermitian,add_div]

theorem arc_self (A : Space d) (pb : B.PosSemidef) (s : ℝ) :
    (A * matPosRpow B (s/2)) * (A * matPosRpow B (s/2))ᴴ =
      powerArc A B s := by
  rw [arc_cross A pb,show (s+s)/2=s by ring]

theorem arc_square (A : Space d) (pb : B.PosSemidef) (s t : ℝ) :
    (fromBlocks (powerArc A B s) (powerArc A B ((s+t)/2))
      (powerArc A B ((s+t)/2)) (powerArc A B t)).PosSemidef := by
  let U := A * matPosRpow B (s/2)
  let V := A * matPosRpow B (t/2)
  let W : Matrix (Fin d ⊕ Fin d) (Fin d) ℂ := Matrix.of (Sum.elim U V)
  have e : W * Wᴴ = fromBlocks (U*Uᴴ) (U*Vᴴ) (V*Uᴴ) (V*Vᴴ) := by
    ext i j
    cases i <;> cases j <;> rfl
  have h := posSemidef_self_mul_conjTranspose W
  rw [e] at h
  unfold U V at h
  rw [arc_self A pb,arc_self A pb,arc_cross A pb,arc_cross A pb,add_comm t s] at h
  exact h

theorem bare_arc (ht : StateFamily T) (ct : IsCompact T) (A : Space d) (pb : B.PosSemidef)
    (a : powerArc A B 0 ∈ bareRegion T) (b : powerArc A B 1 ∈ bareRegion T)
    (hh : h ∈ Icc (0:ℝ) 1) : powerArc A B h ∈ bareRegion T := by
  refine interval_fill ((bareRegion_compact ht ct).isClosed.preimage (arc_continuous A pb))
    a b ?_ hh
  intro s u t v
  apply bare_mid_blocks u v _ (arc_square A pb s t)
  rw [← arc_self A pb]
  exact posSemidef_self_mul_conjTranspose _

theorem arc_base_le (A : Space d) (pb : B.PosSemidef) :
    powerArc A B 0 ≤ A*Aᴴ := by
  have p := posSemidef_self_mul_conjTranspose ((1 : Space d) - matPosRpow B 0)
  rw [conjTranspose_sub,conjTranspose_one,(isPSD_matPosRpow pb.isHermitian _).1.eq,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    matPosRpow_mul_matPosRpow pb.isHermitian,zero_add,sub_self,sub_zero] at p
  have q := p.mul_mul_conjTranspose_same A
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← Matrix.le_iff] at q

theorem bare_lower {U : Set (Space d)} (a : X ∈ bareRegion U) (p : Z.PosSemidef)
    (b : Z ≤ X) : Z ∈ bareRegion U := by
  refine ⟨p,?_⟩
  intro n f hf
  obtain ⟨u,hu⟩ := a.2 n f hf
  exact ⟨u,(hf.order p a.1 b).trans hu⟩

def relativeArc (X Z : Space d) (t : ℝ) :=
  powerArc (matPosRpow X (1/2)) (tilt X Z 1) t

theorem bare_relative (ht : StateFamily T) (ct : IsCompact T)
    (a : X ∈ bareRegion T) (b : Y ∈ bareRegion T)
    (pz : Z.PosSemidef) (zy : Z ≤ Y) (s : supportProj X * Z = Z)
    (hh : h ∈ Icc (0:ℝ) 1) : relativeArc X Z h ∈ bareRegion T := by
  have pw := tilt_psd a.1 pz 1
  apply bare_arc ht ct _ pw _ _ hh
  · apply bare_lower a
    · rw [← arc_self _ pw]
      exact posSemidef_self_mul_conjTranspose _
    apply (arc_base_le _ pw).trans
    rw [(isPSD_matPosRpow a.1.isHermitian _).1.eq,matPosRpow_mul_matPosRpow a.1.isHermitian,
      add_halves,matPosRpow_one_eq_self (moment_isPSD a.1)]
  · rw [powerArc,matPosRpow_one_eq_self (moment_isPSD pw),
      (isPSD_matPosRpow a.1.isHermitian _).1.eq,supported_recover a.1 pz s]
    exact bare_lower b pz zy

/-- Iterate operations with independent choices of the two inputs, and
allow limits. At weight zero the first input remains available by itself. -/
inductive ArcGenerated (T : Set (Space d)) : Space d → Prop where
  | start {X : Space d} (x : BlockGenerated T X) : ArcGenerated T X
  | lower {X Z : Space d} (x : ArcGenerated T X) (p : Z.PosSemidef) (l : Z ≤ X) :
      ArcGenerated T Z
  | mix {X Y Z : Space d} {t : ℝ} (x : ArcGenerated T X) (y : ArcGenerated T Y)
      (pz : Z.PosSemidef) (z : Z ≤ Y) (w : supportProj X * Z = Z)
      (ht : t ∈ Icc (0:ℝ) 1) : ArcGenerated T (relativeArc X Z t)
  | limit {f : ℕ → Space d} {Z : Space d} (u : ∀ n, ArcGenerated T (f n))
      (hlim : Filter.Tendsto f Filter.atTop (nhds Z)) : ArcGenerated T Z

theorem arcs_sound (ht : StateFamily T) (ct : IsCompact T) :
    {Y | ArcGenerated T Y} ⊆ bareRegion T := by
  intro Y hy
  change ArcGenerated T Y at hy
  induction hy with
  | start x => exact chain_sub ht x
  | lower _ p l i => exact bare_lower i p l
  | mix _ _ p l w t i j => exact bare_relative ht ct i j p l w t
  | limit _ e i => exact (bareRegion_compact ht ct).isClosed.mem_of_tendsto e (Filter.Eventually.of_forall i)

theorem arcs_complete (ht : StateFamily {B,C})
    (u : ∀ G ∈ bareRegion {B,C}, G ≤ B ∨ G ≤ C) :
    {Y | ArcGenerated {B,C} Y} = bareRegion {B,C} := by
  refine Subset.antisymm (arcs_sound ht ((finite_singleton _).insert _).isCompact) ?_
  intro G hg
  rcases u G hg with k|k
  · exact ArcGenerated.lower (.start (.label (by simp))) hg.1 k
  exact ArcGenerated.lower (.start (.label (by simp))) hg.1 k

theorem arcs_gap (r : ℝ) :
    sSup (scoresOn {shortRho} {Y | ArcGenerated {shortP,shortQ} Y} r) < shortNew r ↔
      r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) :=
  short_scores_gap (fun _ k => ArcGenerated.start (.label k))
    (arcs_sound short_states ((finite_singleton _).insert _).isCompact) r

open Filter

theorem arc_positive (A : Space d) (pb : B.PosSemidef) (s : ℝ) :
    (powerArc A B s).PosSemidef := by
  rw [← arc_self A pb]
  exact posSemidef_self_mul_conjTranspose _

theorem trial_arc {f : Space d → ℝ} (hf : Trial d n f)
    (A : Space d) (pb : B.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    f (powerArc A B h) ≤ (1-h)*f (powerArc A B 0) + h*f (powerArc A B 1) := by
  have ps := arc_positive A pb
  have co := hf.continuous (arc_continuous A pb) ps
  let g := fun t : ℝ => (1-t)*f (powerArc A B 0) + t*f (powerArc A B 1)
  have cg : Continuous g := by unfold g; fun_prop
  refine interval_fill (isClosed_le co cg) (by simp [g]) (by simp [g]) ?_ hh
  intro u hu v hv
  change f (powerArc A B u) ≤ g u at hu
  change f (powerArc A B v) ≤ g v at hv
  have av : f (powerArc A B ((u+v)/2)) + f (powerArc A B ((u+v)/2)) ≤
      f (powerArc A B u) + f (powerArc A B v) := by
    obtain ⟨Q,pq,eq⟩ := hf
    rw [eq _ (ps _),eq _ (ps u),eq _ (ps v)]
    have w := expectation_positive (mid_blocks (arc_square A pb u v) n) pq
    simp only [expectation, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add,
      Complex.sub_re, Complex.add_re, sub_nonneg] at w
    exact w
  change f (powerArc A B ((u+v)/2)) ≤ g ((u+v)/2)
  unfold g at *
  linarith

theorem trial_relative {f : Space d → ℝ} (hf : Trial d n f) (px : X.PosDef)
    (py : Y.PosSemidef) (hh : h ∈ Icc (0:ℝ) 1) :
    f (relativeArc X Y h) ≤ (1-h)*f X + h*f Y := by
  have s : matPosRpow X 0 * Y = Y := by
    have a : matPosRpow X 0 = 1 := px.isUnit.mul_right_cancel
      (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD px.posSemidef))
    rw [a, Matrix.one_mul]
  have pb := tilt_psd px.posSemidef py 1
  let A := matPosRpow X (1/2)
  have v := trial_arc hf A pb hh
  have e : powerArc A (tilt X Y 1) 1 = Y := by
    rw [powerArc,matPosRpow_one_eq_self (moment_isPSD pb)]
    unfold A
    rw [(isPSD_matPosRpow px.isHermitian _).1.eq,supported_recover px.posSemidef py s]
  rw [e] at v
  apply v.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hh.2)
  apply hf.order (arc_positive A pb 0) px.posSemidef
  apply (arc_base_le A pb).trans
  unfold A
  rw [(isPSD_matPosRpow px.isHermitian _).1.eq,matPosRpow_mul_matPosRpow px.isHermitian,
    add_halves,matPosRpow_one_eq_self (moment_isPSD px.posSemidef)]

theorem trial_limit {f : Space d → ℝ} (hf : Trial d n f)
    {u : ℕ → Space d} (pu : ∀ i, (u i).PosSemidef) (lim : Tendsto u atTop (nhds X)) :
    X.PosSemidef ∧ Tendsto (fun i => f (u i)) atTop (nhds (f X)) := by
  have cl : IsClosed {W : Space d | W.PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_Ici
  have px : X.PosSemidef := cl.mem_of_tendsto lim (Eventually.of_forall pu)
  let R := {W : Space d // W.PosSemidef}
  have e : Tendsto (fun i => (⟨u i,pu i⟩ : R)) atTop (nhds (⟨X,px⟩ : R)) :=
    tendsto_subtype_rng.mpr lim
  exact ⟨px,((hf.continuous (continuous_subtype_val (p := fun W : Space d => W.PosSemidef))
    (fun W => W.property)).tendsto _).comp e⟩

def arcLimit (X Y Z : Space d) (h : ℝ) : Prop :=
  ∃ u v : ℕ → Space d, (∀ i, (u i).PosDef) ∧ (∀ i, (v i).PosSemidef) ∧
    Tendsto u atTop (nhds X) ∧ Tendsto v atTop (nhds Y) ∧
    Tendsto (fun i => relativeArc (u i) (v i) h) atTop (nhds Z)

theorem trial_arc_limit {f : Space d → ℝ} (hf : Trial d n f)
    (hh : h ∈ Icc (0:ℝ) 1) (lim : arcLimit X Y Z h) :
    f Z ≤ (1-h)*f X + h*f Y := by
  obtain ⟨u,v,p,q,a,b,k⟩ := lim
  have w := (trial_limit hf (fun i => arc_positive _
    (tilt_psd (p i).posSemidef (q i) 1) _) k).2
  exact le_of_tendsto_of_tendsto' w
    ((tendsto_const_nhds.mul (trial_limit hf (fun i => (p i).posSemidef) a).2).add
      (tendsto_const_nhds.mul (trial_limit hf q b).2))
    (fun i => trial_relative hf (p i) (q i) hh)

theorem bare_arc_limit (a : X ∈ bareRegion T) (b : Y ∈ bareRegion T)
    (hh : h ∈ Icc (0:ℝ) 1) (lim : arcLimit X Y Z h) : Z ∈ bareRegion T := by
  constructor
  · obtain ⟨u,v,p,q,_,_,k⟩ := lim
    have cl : IsClosed {W : Space d | W.PosSemidef} := by
      simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_Ici
    exact cl.mem_of_tendsto k (Eventually.of_forall fun i =>
      arc_positive _ (tilt_psd (p i).posSemidef (q i) 1) _)
  intro n f hf
  have s := trial_arc_limit hf hh lim
  rcases le_total (f X) (f Y) with l|l
  · obtain ⟨i,k⟩ := b.2 n f hf
    exact ⟨i,le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr l)]) k⟩
  obtain ⟨i,k⟩ := a.2 n f hf
  exact ⟨i,le_trans (by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr l)]) k⟩

theorem identity_noise (px : X.PosSemidef) (py : Y.PosSemidef) {ε : ℕ → ℝ}
    (p : ∀ i, 0 < ε i) (z : Tendsto ε atTop (nhds 0))
    (k : Tendsto (fun i => relativeArc (X + ε i • 1) (Y + ε i • 1) h) atTop (nhds Z)) :
    arcLimit X Y Z h := by
  have pos (i : ℕ) : (ε i • (1 : Space d)).PosDef :=
    Matrix.PosDef.one.smul (p i)
  have t (A : Space d) : Tendsto (fun i => A + ε i • 1) atTop (nhds A) := by
    simpa using (tendsto_const_nhds (x := A)).add
      (z.smul (tendsto_const_nhds (x := (1 : Space d))))
  exact ⟨_,_,fun i => Matrix.PosDef.posSemidef_add px (pos i),
    fun i => py.add (pos i).posSemidef,t X,t Y,k⟩

inductive LimitGenerated (T : Set (Space d)) : Space d → Prop where
  | start {X : Space d} (x : ArcGenerated T X) : LimitGenerated T X
  | mix {X Y Z : Space d} {t : ℝ} (x : LimitGenerated T X) (y : LimitGenerated T Y)
      (ht : t ∈ Icc (0:ℝ) 1) (l : arcLimit X Y Z t) : LimitGenerated T Z
  | lower {X Z : Space d} (x : LimitGenerated T X) (p : Z.PosSemidef) (l : Z ≤ X) :
      LimitGenerated T Z
  | limit {f : ℕ → Space d} {Z : Space d} (u : ∀ n, LimitGenerated T (f n))
      (e : Tendsto f atTop (nhds Z)) : LimitGenerated T Z

theorem limit_sound (ht : StateFamily T) (ct : IsCompact T) :
    {Y | LimitGenerated T Y} ⊆ bareRegion T := by
  intro Y hy
  change LimitGenerated T Y at hy
  induction hy with
  | start x => exact arcs_sound ht ct x
  | mix _ _ t l i j => exact bare_arc_limit i j t l
  | lower _ p l i => exact bare_lower i p l
  | limit _ e i => exact (bareRegion_compact ht ct).isClosed.mem_of_tendsto e (Eventually.of_forall i)

theorem limit_generated_gap (r : ℝ) :
    sSup (scoresOn {shortRho} {Y | LimitGenerated {shortP,shortQ} Y} r) < shortNew r ↔
      r ∈ Ioo shortR0 (shortR0 + 3/10*Real.log 2) :=
  short_scores_gap (fun _ k => LimitGenerated.start (.start (.label k)))
    (limit_sound short_states ((finite_singleton _).insert _).isCompact) r

open scoped Matrix.Norms.Frobenius Topology

theorem arc_cluster {u v : ℕ → Space d} (pu : ∀ i, (u i).PosDef)
    (pv : ∀ i, (v i).PosSemidef) (lu : Tendsto u atTop (𝓝 X))
    (lv : Tendsto v atTop (𝓝 Y)) (hh : h ∈ Icc (0:ℝ) 1) :
    ∃ Z : Space d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => relativeArc (u (φ i)) (v (φ i)) h) atTop (𝓝 Z) ∧
      arcLimit X Y Z h := by
  let W i := relativeArc (u i) (v i) h
  have pos (i) : (W i).PosSemidef :=
    arc_positive _ (tilt_psd (pu i).posSemidef (pv i) 1) _
  choose R e using fun i => gram_root (pos i)
  let c := (1-h)*X.trace.re + h*Y.trace.re + 1
  have cv : Tendsto (fun i => (1-h)*(u i).trace.re + h*(v i).trace.re)
      atTop (𝓝 ((1-h)*X.trace.re + h*Y.trace.re)) := by
    have ct : Continuous (fun A : Space d => A.trace.re) := by fun_prop
    exact (tendsto_const_nhds.mul ((ct.tendsto _).comp lu)).add
      (tendsto_const_nhds.mul ((ct.tendsto _).comp lv))
  have ev : ∀ᶠ i in atTop, R i ∈ Metric.closedBall (0 : Space d) (Real.sqrt c) := by
    filter_upwards [cv.eventually (gt_mem_nhds (show (1-h)*X.trace.re + h*Y.trace.re < c by
      unfold c; linarith))] with i hi
    rw [Metric.mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [← frobenius_square,sq,Matrix.trace_mul_comm,e]
    have k := trial_relative (trial_trace d 1) (pu i) (pv i) hh
    simp only [pow_one] at k
    exact k.trans hi.le
  obtain ⟨A,_,φ,m,a⟩ := (isCompact_closedBall _ _).tendsto_subseq' ev.frequently
  have cc : Continuous (fun N : Space d => N*Nᴴ) := by fun_prop
  have lim : Tendsto (fun i => W (φ i)) atTop (𝓝 (A*Aᴴ)) := by
    simpa only [Function.comp_def,e] using (cc.tendsto _).comp a
  exact ⟨_,φ,m,lim,u ∘ φ,v ∘ φ,fun i => pu _,fun i => pv _,
    lu.comp m.tendsto_atTop,lv.comp m.tendsto_atTop,lim⟩

theorem noise_cluster (a : X ∈ bareRegion T) (b : Y ∈ bareRegion T)
    (hh : h ∈ Icc (0:ℝ) 1) {ε : ℕ → ℝ} (p : ∀ i, 0 < ε i) (z : Tendsto ε atTop (𝓝 0)) :
    ∃ Z ∈ bareRegion T, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => relativeArc (X + ε (φ i) • 1) (Y + ε (φ i) • 1) h) atTop (𝓝 Z) ∧
      ∀ (k : ℕ) (f : Space d → ℝ), Trial d k f → f Z ≤ (1-h)*f X + h*f Y := by
  have pos (i : ℕ) : (ε i • (1 : Space d)).PosDef := Matrix.PosDef.one.smul (p i)
  have t (A : Space d) : Tendsto (fun i => A + ε i • 1) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).add
      (z.smul (tendsto_const_nhds (x := (1 : Space d))))
  obtain ⟨Z,φ,m,k,l⟩ := arc_cluster (fun i => Matrix.PosDef.posSemidef_add a.1 (pos i))
    (fun i => b.1.add (pos i).posSemidef) (t X) (t Y) hh
  exact ⟨Z,bare_arc_limit a b hh l,φ,m,k,fun _ _ hf => trial_arc_limit hf hh l⟩

def splitInput (t : ℝ) : Space 2 := diagonal ![1,(t : ℂ)]

theorem splitInput_cont : Continuous splitInput := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [splitInput] <;> fun_prop

theorem splitInput_pos {t : ℝ} (p : 0 < t) : (splitInput t).PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i
  · exact zero_lt_one
  exact Complex.zero_lt_real.mpr p

theorem splitInput_root {t : ℝ} (p : 0 < t) :
    matPosRpow (splitInput t) (1/2) = splitInput (Real.sqrt t) := by
  have e : (1 : Space 2)ᴴ * 1 = 1 := by simp
  have f : (1 : Space 2) * (1 : Space 2)ᴴ = 1 := by simp
  have k : splitInput t = (1 : Space 2) * diagonal (fun i => ((![1,t] i : ℝ) : ℂ)) * 1ᴴ := by
    simp [splitInput]
  rw [matPosRpow_eq_of_unitary_diag (splitInput_pos p).isHermitian e f ![1,t] k,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one,splitInput,Real.sqrt_eq_rpow]
  congr 1
  funext i
  fin_cases i <;> simp [p]

theorem arc_lift (px : X.PosDef) (B : Space d) (h : ℝ) :
    let A := matPosRpow X (1/2)
    relativeArc X (A * B * Aᴴ) h = A * matPosRpow B h * Aᴴ := by
  have s : matPosRpow X 0 = 1 := px.isUnit.mul_right_cancel
    (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD px.posSemidef))
  dsimp only
  have u : tilt X (matPosRpow X (1/2) * B * (matPosRpow X (1/2))ᴴ) 1 = B := by
    rw [tilt,(isPSD_matPosRpow px.isHermitian _).1.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      matPosRpow_mul_matPosRpow px.isHermitian,show (-1:ℝ)/2 + 1/2 = 0 by ring,s,Matrix.one_mul,
      Matrix.mul_assoc,matPosRpow_mul_matPosRpow px.isHermitian,
      show (1:ℝ)/2 + -1/2 = 0 by ring,s,Matrix.mul_one]
  rw [relativeArc,u,powerArc]

theorem arc_split_limit {D : Space 2} (pd : D.PosSemidef) (h : ℝ) :
    let P := splitInput 0
    arcLimit P (P * D * Pᴴ) (P * matPosRpow D h * Pᴴ) h := by
  let ε := fun n : ℕ => (1:ℝ)/(n+1)
  have p (i) : 0 < ε i := by unfold ε; positivity
  have z : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let R := fun i => matPosRpow (splitInput (ε i)) (1/2)
  have l : Tendsto R atTop (nhds (splitInput 0)) := by
    have c := (splitInput_cont.tendsto (Real.sqrt 0)).comp (Real.continuous_sqrt.tendsto 0)
    simpa only [Real.sqrt_zero, Function.comp_def, R, splitInput_root (p _)] using c.comp z
  have lim (B : Space 2) : Tendsto (fun i => R i * B * (R i)ᴴ) atTop
      (nhds (splitInput 0 * B * (splitInput 0)ᴴ)) := by
    have a : Continuous (fun A : Space 2 => A * B * Aᴴ) := by fun_prop
    exact (a.tendsto _).comp l
  refine ⟨fun i => splitInput (ε i),fun i => R i * D * (R i)ᴴ,
    fun i => splitInput_pos (p i),fun i => pd.mul_mul_conjTranspose_same _,
    (splitInput_cont.tendsto _).comp z,lim _,?_⟩
  exact (lim (matPosRpow D h)).congr (fun i => (arc_lift (splitInput_pos (p i)) D h).symm)

def splitUnit : Space 2 := !![1,1;1,1]

theorem splitUnit_psd : splitUnit.PosSemidef := by
  let U : Space 2 := !![1,0;1,0]
  have eq : U * Uᴴ = splitUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,splitUnit,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [← eq]
  exact posSemidef_self_mul_conjTranspose _

theorem splitUnit_power (h : ℝ) :
    matPosRpow splitUnit h = Real.exp ((h-1)*Real.log 2) • splitUnit := by
  let A := Real.exp (Real.log 2) • (1 : Space 2)
  have pa : A.PosSemidef := Matrix.PosSemidef.one.smul (Real.exp_pos _).le
  have eq : splitUnit * splitUnit = splitUnit * A := by
    unfold A
    rw [Matrix.mul_smul, Matrix.mul_one,Real.exp_log (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [splitUnit,Matrix.mul_apply,Fin.sum_univ_succ,Complex.real_smul]
  have q := meet_pair_intertwine splitUnit_psd.isHermitian pa.isHermitian eq (h-1)
  unfold A at q
  rw [moment_exp_scale Matrix.PosSemidef.one,moment_power_id,Matrix.mul_smul,Matrix.mul_one] at q
  conv_lhs at q => rhs; rw [← matPosRpow_one_eq_self (moment_isPSD splitUnit_psd)]
  rw [matPosRpow_mul_matPosRpow splitUnit_psd.isHermitian,sub_add_cancel] at q
  exact q

theorem arc_limit_ambiguity (hh : h ∈ Ioo (0:ℝ) 1) :
    let P := splitInput 0
    let Z := Real.exp ((h-1)*Real.log 2) • P
    P ∈ flatStates 2 ∧ arcLimit P P P h ∧ arcLimit P P Z h ∧ Z ≠ P := by
  let P := splitInput 0
  have eq : P * splitUnit * Pᴴ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,splitInput,splitUnit,Matrix.mul_apply,Fin.sum_univ_succ]
  have id : P * (1:Space 2) * Pᴴ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,splitInput,Matrix.mul_apply,Fin.sum_univ_succ]
  have a := arc_split_limit splitUnit_psd h
  have b := arc_split_limit (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)) h
  dsimp only at a b
  rw [moment_power_id,id] at b
  rw [eq,splitUnit_power,Matrix.mul_smul,Matrix.smul_mul,eq] at a
  refine ⟨⟨?_,?_⟩,b,a,?_⟩
  · change P.PosSemidef
    rw [← id, Matrix.mul_one]
    exact posSemidef_self_mul_conjTranspose _
  · simp [splitInput,trace,Fin.sum_univ_succ]
  · intro e
    have k := congrArg (fun A : Space 2 => (A 0 0).re) e
    have u := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hh.2)
      (Real.log_pos (by norm_num : (1:ℝ)<2)))
    rw [Matrix.smul_apply,Complex.smul_re,smul_eq_mul] at k
    exact u.ne (by simpa only [show (splitInput 0 0 0).re = 1 by simp [splitInput],mul_one] using k)

end QuantumSpectral

#print axioms QuantumSpectral.scoresOn
#print axioms QuantumSpectral.scoresOn_exact
#print axioms QuantumSpectral.scoresOn_pair
#print axioms QuantumSpectral.BlockGenerated
#print axioms QuantumSpectral.chain_sub
#print axioms QuantumSpectral.short_scores
#print axioms QuantumSpectral.short_scores_gap
#print axioms QuantumSpectral.short_generated
#print axioms QuantumSpectral.short_two_uniform
#print axioms QuantumSpectral.interval_fill
#print axioms QuantumSpectral.powerArc
#print axioms QuantumSpectral.arc_continuous
#print axioms QuantumSpectral.arc_cross
#print axioms QuantumSpectral.arc_self
#print axioms QuantumSpectral.arc_square
#print axioms QuantumSpectral.bare_arc
#print axioms QuantumSpectral.arc_base_le
#print axioms QuantumSpectral.bare_lower
#print axioms QuantumSpectral.relativeArc
#print axioms QuantumSpectral.bare_relative
#print axioms QuantumSpectral.ArcGenerated
#print axioms QuantumSpectral.arcs_sound
#print axioms QuantumSpectral.arcs_complete
#print axioms QuantumSpectral.arcs_gap
#print axioms QuantumSpectral.arc_positive
#print axioms QuantumSpectral.trial_arc
#print axioms QuantumSpectral.trial_relative
#print axioms QuantumSpectral.trial_limit
#print axioms QuantumSpectral.arcLimit
#print axioms QuantumSpectral.trial_arc_limit
#print axioms QuantumSpectral.bare_arc_limit
#print axioms QuantumSpectral.identity_noise
#print axioms QuantumSpectral.LimitGenerated
#print axioms QuantumSpectral.limit_sound
#print axioms QuantumSpectral.limit_generated_gap
#print axioms QuantumSpectral.arc_cluster
#print axioms QuantumSpectral.noise_cluster
#print axioms QuantumSpectral.splitInput
#print axioms QuantumSpectral.splitInput_cont
#print axioms QuantumSpectral.splitInput_pos
#print axioms QuantumSpectral.splitInput_root
#print axioms QuantumSpectral.arc_lift
#print axioms QuantumSpectral.arc_split_limit
#print axioms QuantumSpectral.splitUnit
#print axioms QuantumSpectral.splitUnit_psd
#print axioms QuantumSpectral.splitUnit_power
#print axioms QuantumSpectral.arc_limit_ambiguity
