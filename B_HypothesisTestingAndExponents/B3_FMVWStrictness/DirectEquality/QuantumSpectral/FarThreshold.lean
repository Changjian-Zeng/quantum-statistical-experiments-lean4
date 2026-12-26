import QuantumSpectral.Reading

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter ZeroInterDuality MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {S T D : Set (Space m)} {X : Space m} {a : ℝ}

/-- Positive matrices dominated in every degree by the given family itself. -/
def bareRegion (T : Set (Space m)) : Set (Space m) :=
  {X | X.PosSemidef ∧ TrialMax (fun Y : ↥T => Y.val) X}

/-- For a strictly separating trial a single finite threshold suffices. -/
theorem far_separation (hx : X ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (h : ¬ TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X)) :
    ∃ b : ℝ, ∀ r : ℝ, b < r → strongRate {X} T r + a < r := by
  let C := Real.exp (-a) • X
  have hc : C.PosSemidef := hx.1.smul (Real.exp_pos _).le
  change ¬ TrialMax (fun Y : ↥T => Y.val) C at h
  unfold TrialMax at h
  push Not at h
  obtain ⟨n,f,hf,bad⟩ := h
  obtain ⟨Y,hy⟩ := ht.1
  have py := (ht.2 Y hy).1
  have sep : f Y < f C := bad ⟨Y,hy⟩
  by_cases hn : n = 0
  · subst n
    exact False.elim (sep.ne (hf.at_zero py hc))
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have pc := lt_of_le_of_lt (hf.nonneg py) sep
  refine ⟨(f 1 / f C) / n, fun r hr => ?_⟩
  have high : f 1 < Real.exp ((n:ℝ)*r) * f C := by
    apply (div_lt_iff₀ pc).mp
    have k := (div_lt_iff₀ pn).mp hr
    rw [mul_comm r] at k
    exact k.trans_le (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  by_contra! ge
  have tr := (strong_power hx ht ct r (r-a)).1.mp (sub_le_iff_le_add.mpr ge)
  obtain ⟨⟨Z,hZ⟩,hz⟩ := tr n f hf
  have e : Real.exp (r-a) • X = Real.exp r • C := by
    rw [show C = Real.exp (-a) • X from rfl,smul_smul,← Real.exp_add,sub_eq_add_neg]
  change f (Real.exp (r-a) • X) ≤ f Z at hz
  rw [e,hf.exp_scale hc] at hz
  rcases hZ with hZ | ⟨W,hw,rfl⟩
  · have le : Z ≤ 1 := Matrix.le_iff.mpr (state_effect hZ.1 hZ.2).2
    exact high.not_ge (hz.trans (hf.order hZ.1 PosSemidef.one le))
  · rw [hf.exp_scale (ht.2 W hw).1] at hz
    exact (show f W < f C from bad ⟨W,hw⟩).not_ge
      (le_of_mul_le_mul_left hz (Real.exp_pos _))

theorem bare_trial_rate (hx : X ∈ flatStates m) (ht : StateFamily T)
    (h : TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X)) (r : ℝ) :
    r ≤ strongRate {X} T r + a := by
  apply sub_le_iff_le_add.mp
  apply rate_from_trials hx ht
  intro n f hf
  obtain ⟨⟨Y,hy⟩,hit⟩ := h n f hf
  refine ⟨⟨_,Or.inr ⟨Y,hy,rfl⟩⟩,?_⟩
  change f (Real.exp (r-a) • X) ≤ f (Real.exp r • Y)
  rw [sub_eq_add_neg,Real.exp_add,mul_smul,hf.exp_scale (hx.1.smul (Real.exp_pos _).le),
    hf.exp_scale (ht.2 Y hy).1]
  exact mul_le_mul_of_nonneg_left hit (Real.exp_pos _).le

/-- The threshold indices need no order, and even the source may be noncompact. -/
theorem far_threshold_cofinal (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ b : ℝ, ∃ i, b < r i) (a : ℝ) :
    (∀ i, ∀ X ∈ S, r i ≤ strongRate {X} T (r i) + a) ↔
    ∀ X ∈ S, TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X) := by
  constructor
  · intro h X hx
    by_contra bad
    obtain ⟨b,hb⟩ := far_separation (X := X) (hs.2 X hx) ht ct bad
    obtain ⟨i,hi⟩ := hr b
    exact (hb _ hi).not_ge (h i X hx)
  · exact fun h i X hx => bare_trial_rate (hs.2 X hx) ht (h X hx) _

theorem far_threshold (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (a : ℝ) :
    (∀ i, ∀ X ∈ S, r i ≤ strongRate {X} T (r i) + a) ↔
    ∀ X ∈ S, TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X) :=
  far_threshold_cofinal hs ht ct (fun b => (hr.eventually (eventually_gt_atTop b)).exists) a

theorem far_region_inclusion (hs : StateFamily S) (a : ℝ) :
    (∀ X ∈ S, TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X)) ↔
    ∀ X ∈ bareRegion S, Real.exp (-a) • X ∈ bareRegion T := by
  constructor
  · rintro h X ⟨px,hx⟩
    refine ⟨px.smul (Real.exp_pos _).le,?_⟩
    intro n f hf
    obtain ⟨⟨Z,hZ⟩,hz⟩ := hx n f hf
    obtain ⟨Y,hy⟩ := h Z hZ n f hf
    refine ⟨Y,le_trans ?_ hy⟩
    rw [hf.exp_scale px,hf.exp_scale (hs.2 Z hZ).1]
    exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
  · intro h X hx
    exact (h X ⟨(hs.2 X hx).1,fun _ _ _ => ⟨⟨X,hx⟩,le_rfl⟩⟩).2


theorem far_nonneg (hs : StateFamily S) (ht : StateFamily T)
    (h : ∀ X ∈ S, TrialMax (fun Y : ↥T => Y.val) (Real.exp (-a) • X)) : 0 ≤ a := by
  obtain ⟨X,hx⟩ := hs.1
  have lo := bare_trial_rate (hs.2 X hx) ht (h X hx) 0
  have hi := rate_upper (hs.single hx) ht 0
  rw [max_self] at hi
  exact lo.trans ((add_le_add_left hi a).trans_eq (zero_add _))

/-- Extend trial inequalities, not the particular maximizers, by continuity.
Only the restriction of a trial to positive matrices is determined. -/
theorem trial_dense_extension (hs : StateFamily S) (hT : ∀ Y ∈ T, Y.PosSemidef)
    (nt : T.Nonempty) (ct : IsCompact T) (sd : D ⊆ S) (ds : S ⊆ closure D)
    (u : ℝ) (hu : 0 ≤ u) :
    (∀ X ∈ D, TrialMax (fun Y : ↥T => Y.val) (u • X)) ↔
    ∀ X ∈ S, TrialMax (fun Y : ↥T => Y.val) (u • X) := by
  refine ⟨?_,fun h X hx => h X (sd hx)⟩
  intro h X hx n f hf
  obtain ⟨P,hp,e⟩ := hf
  let g (Z : Space m) := expectation (matTensorPow Z n) P
  have cg : Continuous g := by
    have cw : Continuous (fun Z : Space m => matTensorPow Z n) := word_continuous n
    unfold g expectation
    fun_prop
  obtain ⟨Y,hy,top⟩ := ct.exists_isMaxOn nt cg.continuousOn
  have sub : D ⊆ {Z | g (u • Z) ≤ g Y} := by
    intro Z hz
    obtain ⟨⟨W,hw⟩,hit⟩ := h Z hz n f ⟨P,hp,e⟩
    change f (u • Z) ≤ f W at hit
    rw [e _ ((hs.2 Z (sd hz)).1.smul hu),e W (hT W hw)] at hit
    exact hit.trans (top hw)
  refine ⟨⟨Y,hy⟩,?_⟩
  change f (u • X) ≤ f Y
  rw [e _ ((hs.2 X hx).1.smul hu),e Y (hT Y hy)]
  exact closure_minimal sub
    (isClosed_le (cg.comp (continuous_id.const_smul u)) continuous_const) (ds hx)

theorem fixed_threshold_dense (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    (sd : D ⊆ S) (ds : S ⊆ closure D) (r a : ℝ) :
    (∀ X ∈ D, r ≤ strongRate {X} T r + a) ↔
    ∀ X ∈ S, r ≤ strongRate {X} T r + a := by
  refine ⟨?_,fun h X hx => h X (sd hx)⟩
  intro h X hx
  apply sub_le_iff_le_add.mp
  apply (strong_power (X := X) (hs.2 X hx) ht ct r (r-a)).1.mpr
  have nt : (augmentedTests T r).Nonempty := ⟨X,Or.inl (hs.2 X hx)⟩
  refine (trial_dense_extension hs (fun Y hy => augmented_pos ht r ⟨Y,hy⟩) nt
    (augmented_compact ht ct r) sd ds _ (Real.exp_pos _).le).mp ?_ X hx
  exact fun Z hz => (strong_power (X := Z) (hs.2 Z (sd hz)) ht ct r (r-a)).1.mp
    (sub_le_iff_le_add.mpr (h Z hz))

theorem far_threshold_dense (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ b : ℝ, ∃ i, b < r i)
    (d : ι → Set (Space m)) (sd : ∀ i, d i ⊆ S) (ds : ∀ i, S ⊆ closure (d i)) (a : ℝ) :
    (∀ i, ∀ X ∈ d i, r i ≤ strongRate {X} T (r i) + a) ↔
    ∀ X ∈ bareRegion S, Real.exp (-a) • X ∈ bareRegion T := by
  rw [← far_region_inclusion hs,← far_threshold_cofinal hs ht ct hr]
  exact forall_congr' fun i => fixed_threshold_dense hs ht ct (sd i) (ds i) _ _


open Topology

def bareScales (S T : Set (Space m)) : Set ℝ :=
  {c | 1 ≤ c ∧ ∀ X ∈ bareRegion S, c⁻¹ • X ∈ bareRegion T}

theorem source_gap_le (hs : StateFamily S) (ht : StateFamily T) (r a : ℝ) :
    sSup (sourceDifferences S T r) ≤ a ↔ ∀ X ∈ S, r ≤ strongRate {X} T r + a := by
  have ub : BddAbove (sourceDifferences S T r) := by
    refine ⟨r,?_⟩
    rintro _ ⟨X,hx,rfl⟩
    exact sub_le_self _ (rate_nonneg (hs.single hx) ht r)
  constructor
  · intro h X hx
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((le_csSup ub ⟨X,hx,rfl⟩).trans h)
  · intro h
    apply csSup_le (hs.1.image _)
    rintro _ ⟨X,hx,rfl⟩
    exact sub_le_iff_le_add.mpr ((h X hx).trans_eq (add_comm _ _))

theorem source_gap_mono (hs : StateFamily S) (ht : StateFamily T) :
    Monotone (fun r => sSup (sourceDifferences S T r)) := by
  intro r s hrs
  apply (source_gap_le hs ht r _).mpr
  intro X hx
  have h := (source_gap_le hs ht s _).mp le_rfl X hx
  have k := (rate_shift (hs.single hx) ht hrs).2
  linarith

theorem bare_scales_iff (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    (a : ℝ) :
    Real.exp a ∈ bareScales S T ↔
    ∀ r : ℝ, sSup (sourceDifferences S T r) ≤ a := by
  simp only [source_gap_le hs ht]
  rw [far_threshold_cofinal hs ht ct (r := fun x : ℝ => x) (fun b => exists_gt b)]
  constructor
  · rintro ⟨_,h⟩
    rw [far_region_inclusion hs,Real.exp_neg]
    exact h
  · intro h
    refine ⟨Real.one_le_exp_iff.mpr (far_nonneg hs ht h),?_⟩
    rw [← Real.exp_neg]
    exact (far_region_inclusion hs _).mp h

/-- Finite least dilation or divergence along every diverging threshold sequence.
No real-valued supremum of an unbounded set is interpreted as infinity. -/
theorem far_threshold_limit (hs : StateFamily S) (ht : StateFamily T) (ct : IsCompact T)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    (IsLeast (bareScales S T) (sInf (bareScales S T)) ∧
      Tendsto (fun i => sSup (sourceDifferences S T (r i))) atTop
        (𝓝 (Real.log (sInf (bareScales S T))))) ∨
    (bareScales S T = ∅ ∧
      Tendsto (fun i => sSup (sourceDifferences S T (r i))) atTop atTop) := by
  let G := fun s => sSup (sourceDifferences S T s)
  have mono : Monotone G := source_gap_mono hs ht
  have upper (c : ℝ) (hc : c ∈ bareScales S T) : ∀ s, G s ≤ Real.log c :=
    (bare_scales_iff hs ht ct _).mp (by rwa [Real.exp_log (zero_lt_one.trans_le hc.1)])
  rcases (bareScales S T).eq_empty_or_nonempty with he | ⟨c,hc⟩
  · refine Or.inr ⟨he,tendsto_atTop.2 fun a => ?_⟩
    have bad : ¬ ∀ s, G s ≤ a := by
      intro h
      have mem := (bare_scales_iff hs ht ct a).mpr h
      rw [he] at mem
      exact mem
    push Not at bad
    obtain ⟨s,hs'⟩ := bad
    filter_upwards [hr.eventually (eventually_ge_atTop s)] with i hi
    exact hs'.le.trans (mono hi)
  · let b := sSup (range G)
    have lub : IsLUB (range G) b :=
      isLUB_csSup (range_nonempty G) ⟨Real.log c,by rintro _ ⟨s,rfl⟩; exact upper c hc s⟩
    have least : IsLeast (bareScales S T) (Real.exp b) := by
      refine ⟨(bare_scales_iff hs ht ct b).mpr (fun s => lub.1 (mem_range_self s)),?_⟩
      intro u hu
      apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le hu.1)).mp
      apply lub.2
      rintro _ ⟨s,rfl⟩
      exact upper u hu s
    left
    rw [least.csInf_eq,Real.log_exp]
    refine ⟨least,tendsto_order.2 ⟨?_,?_⟩⟩
    · intro a ha
      have bad : ¬ ∀ s, G s ≤ a := by
        intro h
        apply ha.not_ge
        apply lub.2
        rintro _ ⟨s,rfl⟩
        exact h s
      push Not at bad
      obtain ⟨s,hs'⟩ := bad
      filter_upwards [hr.eventually (eventually_ge_atTop s)] with i hi
      exact hs'.trans_le (mono hi)
    · exact fun a ha => Eventually.of_forall fun i => lt_of_le_of_lt
        (lub.1 (mem_range_self (r i))) ha

end QuantumSpectral

#print axioms QuantumSpectral.bareRegion
#print axioms QuantumSpectral.far_separation
#print axioms QuantumSpectral.bare_trial_rate
#print axioms QuantumSpectral.far_threshold_cofinal
#print axioms QuantumSpectral.far_threshold
#print axioms QuantumSpectral.far_region_inclusion
#print axioms QuantumSpectral.far_nonneg
#print axioms QuantumSpectral.trial_dense_extension
#print axioms QuantumSpectral.fixed_threshold_dense
#print axioms QuantumSpectral.far_threshold_dense
#print axioms QuantumSpectral.bareScales
#print axioms QuantumSpectral.source_gap_le
#print axioms QuantumSpectral.source_gap_mono
#print axioms QuantumSpectral.bare_scales_iff
#print axioms QuantumSpectral.far_threshold_limit
