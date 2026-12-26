module

public import QuantumCritical.FMVW2025.FMVWBounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Oriented Circle Matrix Harmonic Mean & Tensor Square-Root Domination (`CircleHarmonic.lean`)

This module constructs the oriented `2 × 2` circle harmonic-mean operator `circleH = ℋ(I + (1/20) W)`
and `circleM = 2^{-1/2} circleH ≻ 0` on `AddCircle (1 : ℝ)`, together with its explicit rational
completing-the-square lower bound `H_cts ≼ₗ circleH` (`M_cts ≼ₗ circleM`), proving unconditionally
for EVERY blocklength `n : ℕ`:
1. `isPD_circleM : IsPD circleM` and `isPD_M_cts : IsPD M_cts`;
2. `M_cts_le_circleM : M_cts ≼ₗ circleM`;
3. `circleM_tensorPow_le_sqrt_altSum : matTensorPow circleM n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)`;
4. `M_cts_tensorPow_le_sqrt_altSum : matTensorPow M_cts n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)`,
   where `altSum n = P_alt^{⊗ n} + Q_alt^{⊗ n}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators MeasureTheory AddCircle
open scoped ComplexConjugate ComplexOrder ComplexInnerProductSpace Real

/-! ## 1. Normalised Unit Circle `Circle1`, `L¹` Fourier Uniqueness, and Bounded Analytic Algebra -/

/-- Unit-period additive circle `ℝ / ℤ`. -/
abbrev Circle1 : Type := AddCircle (1 : ℝ)

instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-- Normalised probability Haar measure on `Circle1`. -/
abbrev haar1 : Measure Circle1 := @AddCircle.haarAddCircle (1 : ℝ) instFactZeroLtOne

lemma isHermitian_real_smul {d : ℕ} (r : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : ((((r : ℝ)) : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]

lemma measurable_liftIco1 {E : Type*} [MeasurableSpace E] {g : ℝ → E} (hg : Measurable g) :
    Measurable (AddCircle.liftIco (1 : ℝ) 0 g) := by
  unfold AddCircle.liftIco
  exact (hg.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

lemma integral_haar1_liftIco {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x : Circle1, AddCircle.liftIco (1 : ℝ) 0 g x ∂haar1 = ∫ a in (0 : ℝ)..1, g a := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ a : ℝ ∂volume, a ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [hne1] with a ha1 ha_mem
  rw [Set.uIoc_of_le zero_le_one] at ha_mem
  have hico : a ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨le_of_lt ha_mem.1, by simp only [zero_add]; exact lt_of_le_of_ne ha_mem.2 ha1⟩
  exact AddCircle.liftIco_coe_apply hico

lemma fourier_map_add (n : ℤ) (x y : Circle1) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

lemma fourierCoeff_const_circle1 (c : ℂ) (n : ℤ) :
    fourierCoeff (fun _ : Circle1 => c) n = if n = 0 then c else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, fourierCoeff, neg_zero, fourier_zero, one_smul, integral_const]
    simp
  · simp only [hn, ↓reduceIte, fourierCoeff, smul_eq_mul]
    rw [integral_mul_const]
    have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    have h0 : ∫ t : Circle1, fourier (-n) t ∂haar1 = 0 :=
      integral_eq_zero_of_add_right_eq_neg (μ := haar1)
        (fourier_add_half_inv_index hneg zero_lt_one)
    rw [h0, zero_mul]

/-- Continuous radial clamping onto the closed unit disk in `ℂ`. -/
private def clampDisk (z : ℂ) : ℂ :=
  (((max (1 : ℝ) ‖z‖ : ℝ)) : ℂ)⁻¹ * z

private lemma continuous_clampDisk : Continuous clampDisk := by
  unfold clampDisk
  refine Continuous.mul ?_ continuous_id
  refine Continuous.inv₀ (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)) ?_
  intro z
  have h1 : (1 : ℝ) ≤ max (1 : ℝ) ‖z‖ := le_max_left 1 ‖z‖
  exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma norm_clampDisk_le_one (z : ℂ) : ‖clampDisk z‖ ≤ 1 := by
  unfold clampDisk
  have hm_ge1 : (1 : ℝ) ≤ max (1 : ℝ) ‖z‖ := le_max_left 1 ‖z‖
  have hm_pos : 0 < max (1 : ℝ) ‖z‖ := by linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos, inv_mul_eq_div, div_le_one hm_pos]
  exact le_max_right 1 ‖z‖

private lemma clampDisk_eq_self_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : clampDisk z = z := by
  unfold clampDisk
  rw [max_eq_left hz, Complex.ofReal_one, inv_one, one_mul]

/-- If `g ∈ L¹(Circle1)` has all Fourier coefficients equal to zero, then `∫ φ * g = 0`
    for every continuous function `φ : C(Circle1, ℂ)`. -/
lemma integral_continuousMap_mul_eq_zero {g : Circle1 → ℂ} (hg : Integrable g haar1)
    (hfour : ∀ n : ℤ, fourierCoeff g n = 0) (φ : C(Circle1, ℂ)) :
    ∫ x : Circle1, φ x * g x ∂haar1 = 0 := by
  let S : Set C(Circle1, ℂ) := {ψ : C(Circle1, ℂ) | ∫ x : Circle1, ψ x * g x ∂haar1 = 0}
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun ψ : C(Circle1, ℂ) => ∫ x : Circle1, ψ x * g x ∂haar1) := by
      rw [Metric.continuous_iff]
      intro ψ₁ ε hε
      let Cg : ℝ := ∫ x : Circle1, ‖g x‖ ∂haar1
      have hCg_nn : 0 ≤ Cg := integral_nonneg (fun _ => norm_nonneg _)
      refine ⟨ε / (Cg + 1), div_pos hε (by linarith), fun ψ₂ hdist => ?_⟩
      rw [Complex.dist_eq]
      have h1 : Integrable (fun x => ψ₂ x * g x) haar1 :=
        hg.bdd_mul ψ₂.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm ψ₂ x)
      have h2 : Integrable (fun x => ψ₁ x * g x) haar1 :=
        hg.bdd_mul ψ₁.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm ψ₁ x)
      rw [← integral_sub h1 h2]
      calc ‖∫ x : Circle1, (ψ₂ x * g x - ψ₁ x * g x) ∂haar1‖
          ≤ ∫ x : Circle1, ‖ψ₂ x * g x - ψ₁ x * g x‖ ∂haar1 :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : Circle1, ‖ψ₂ - ψ₁‖ * ‖g x‖ ∂haar1 := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hg.norm.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [← sub_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (ContinuousMap.norm_coe_le_norm (ψ₂ - ψ₁) x) (norm_nonneg _)
        _ = ‖ψ₂ - ψ₁‖ * Cg := integral_const_mul _ _
        _ < (ε / (Cg + 1)) * (Cg + 1) := by
            rw [dist_eq_norm] at hdist
            have hlt1 : ‖ψ₂ - ψ₁‖ * Cg ≤ ‖ψ₂ - ψ₁‖ * (Cg + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            have hlt2 : ‖ψ₂ - ψ₁‖ * (Cg + 1) < (ε / (Cg + 1)) * (Cg + 1) :=
              mul_lt_mul_of_pos_right hdist (by linarith)
            exact lt_of_le_of_lt hlt1 hlt2
        _ = ε := div_mul_cancel₀ ε (by linarith)
    exact isClosed_eq hcont continuous_const
  have hspan_sub : (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) : Set C(Circle1, ℂ)) ⊆ S := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨n, rfl⟩
      have h0 := hfour (-n)
      simp only [fourierCoeff, neg_neg, smul_eq_mul] at h0
      exact h0
    · simp [S]
    · intro a b _ _ ha hb
      have hia : Integrable (fun x => a x * g x) haar1 :=
        hg.bdd_mul a.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm a x)
      have hib : Integrable (fun x => b x * g x) haar1 :=
        hg.bdd_mul b.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm b x)
      change ∫ x : Circle1, (a x + b x) * g x ∂haar1 = 0
      simp_rw [add_mul]
      rw [integral_add hia hib, ha, hb, add_zero]
    · intro c a _ ha
      change ∫ x : Circle1, (c * a x) * g x ∂haar1 = 0
      simp_rw [mul_assoc]
      rw [integral_const_mul, ha, mul_zero]
  have htop := @span_fourier_closure_eq_top (1 : ℝ) instFactZeroLtOne
  have hmem_cl : φ ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [htop]; trivial
  exact (closure_minimal hspan_sub hclosed) hmem_cl

/-- `L¹` Fourier uniqueness on `Circle1`: if `g ∈ L¹` has `fourierCoeff g n = 0` for all `n : ℤ`,
    then `g =ᵐ[haar1] 0`. -/
theorem ae_eq_zero_of_fourierCoeff_eq_zero {g : Circle1 → ℂ} (hg : Integrable g haar1)
    (hfour : ∀ n : ℤ, fourierCoeff g n = 0) :
    g =ᵐ[haar1] 0 := by
  let s : Circle1 → ℂ := fun x => star (g x) / (1 + ((‖g x‖ : ℝ) : ℂ))
  have hs_meas : AEStronglyMeasurable s haar1 := by
    have hcont_map : Continuous (fun z : ℂ => star z / (1 + ((‖z‖ : ℝ) : ℂ))) := by
      refine continuous_star.div
        (continuous_const.add (Complex.continuous_ofReal.comp continuous_norm)) ?_
      intro z
      have hpos : (0 : ℝ) < 1 + ‖z‖ := by positivity
      have heq : (1 : ℂ) + ((‖z‖ : ℝ) : ℂ) = (((1 + ‖z‖ : ℝ)) : ℂ) := by push_cast; rfl
      rw [heq]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    exact hcont_map.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hs_norm : ∀ x : Circle1, ‖s x‖ ≤ 1 := by
    intro x
    unfold s
    have hden_re : (1 : ℝ) + ‖g x‖ > 0 := by positivity
    have hden_eq : (1 : ℂ) + ((‖g x‖ : ℝ) : ℂ) = (((1 + ‖g x‖ : ℝ)) : ℂ) := by push_cast; rfl
    rw [hden_eq, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_re,
      div_le_one hden_re]
    linarith [norm_nonneg (g x)]
  have hs_memLp : MemLp s 2 haar1 :=
    MemLp.of_bound hs_meas 1 (Filter.Eventually.of_forall hs_norm)
  let sLp : Lp ℂ 2 haar1 := hs_memLp.toLp s
  have hsum_s := @hasSum_fourier_series_L2 (1 : ℝ) instFactZeroLtOne sLp
  let S : ℕ → Finset ℤ := fun k => Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hS_top : Filter.Tendsto S Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup Int.natAbs, fun k hk z hz => Finset.mem_Icc.mpr ?_⟩
    have hle : z.natAbs ≤ k := le_trans (Finset.le_sup hz) hk
    omega
  let u : ℕ → Lp ℂ 2 haar1 := fun k =>
    ∑ n ∈ S k, fourierCoeff (sLp : Circle1 → ℂ) n • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds sLp) := hsum_s.comp hS_top
  let p : ℕ → C(Circle1, ℂ) := fun k =>
    ∑ n ∈ S k, fourierCoeff (sLp : Circle1 → ℂ) n • @fourier (1 : ℝ) n
  have hup_ae : ∀ k : ℕ, (u k : Circle1 → ℂ) =ᵐ[haar1] fun x => p k x := by
    intro k
    unfold u p
    have hfin : ∀ F : Finset ℤ,
        ((∑ n ∈ F, fourierCoeff (sLp : Circle1 → ℂ) n •
          @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n : Lp ℂ 2 haar1) : Circle1 → ℂ) =ᵐ[haar1]
        fun x => (∑ n ∈ F, fourierCoeff (sLp : Circle1 → ℂ) n • @fourier (1 : ℝ) n : C(Circle1, ℂ)) x := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 haar1] with x hx
        simp only [Finset.sum_empty]
        rw [hx]; rfl
      | insert a F ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add
            (fourierCoeff (sLp : Circle1 → ℂ) a • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ a)
            (∑ n ∈ F, fourierCoeff (sLp : Circle1 → ℂ) n • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n),
          Lp.coeFn_smul (fourierCoeff (sLp : Circle1 → ℂ) a)
            (@fourierLp (1 : ℝ) instFactZeroLtOne 2 _ a),
          @coeFn_fourierLp (1 : ℝ) instFactZeroLtOne 2 _ a,
          ih] with x hadd hsmul hfour hF
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hfour, hF]
        simp
    exact hfin (S k)
  have h_in_meas : TendstoInMeasure haar1 (fun k x => (u k : Circle1 → ℂ) x)
      Filter.atTop (sLp : Circle1 → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hu_lim
  have h_in_meas_p : TendstoInMeasure haar1 (fun k x => p k x) Filter.atTop s :=
    h_in_meas.congr hup_ae hs_memLp.coeFn_toLp
  rcases h_in_meas_p.exists_seq_tendsto_ae with ⟨ns, _, hns_ae⟩
  let φ : ℕ → C(Circle1, ℂ) := fun j =>
    ⟨fun x => clampDisk (p (ns j) x), continuous_clampDisk.comp (p (ns j)).continuous⟩
  have hφ_int0 : ∀ j : ℕ, ∫ x : Circle1, φ j x * g x ∂haar1 = 0 :=
    fun j => integral_continuousMap_mul_eq_zero hg hfour (φ j)
  have hφ_lim : ∫ x : Circle1, s x * g x ∂haar1 = 0 := by
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun j x => φ j x * g x) (f := fun x => s x * g x) (bound := fun x => ‖g x‖)
      (fun j => ((φ j).continuous.aestronglyMeasurable).mul hg.aestronglyMeasurable)
      hg.norm
      (fun j => Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_clampDisk_le_one _))
      (by
        filter_upwards [hns_ae] with x hx
        have hclamp : Filter.Tendsto (fun j => clampDisk (p (ns j) x))
            Filter.atTop (nhds (clampDisk (s x))) :=
          (continuous_clampDisk.continuousAt).tendsto.comp hx
        rw [clampDisk_eq_self_of_norm_le_one (hs_norm x)] at hclamp
        exact hclamp.mul tendsto_const_nhds)
    simp_rw [hφ_int0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hsg_re : ∀ x : Circle1, (s x * g x).re = ‖g x‖ ^ 2 / (1 + ‖g x‖) := by
    intro x
    unfold s
    have hden_pos : 0 < 1 + ‖g x‖ := by positivity
    have h1 : star (g x) / (1 + ((‖g x‖ : ℝ) : ℂ)) * g x =
        (((‖g x‖ ^ 2 / (1 + ‖g x‖) : ℝ)) : ℂ) := by
      have hmul : star (g x) * g x = (((‖g x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hden : (1 : ℂ) + ((‖g x‖ : ℝ) : ℂ) = (((1 + ‖g x‖ : ℝ)) : ℂ) := by push_cast; rfl
      rw [div_mul_eq_mul_div, hmul, hden, ← Complex.ofReal_div]
    rw [h1, Complex.ofReal_re]
  have hint_sg : Integrable (fun x => s x * g x) haar1 :=
    hg.bdd_mul hs_meas (Filter.Eventually.of_forall hs_norm)
  have hint_re : ∫ x : Circle1, (‖g x‖ ^ 2 / (1 + ‖g x‖)) ∂haar1 = 0 := by
    have hre := congrArg Complex.re hφ_lim
    simp only [Complex.zero_re] at hre
    have hcomm : (∫ x : Circle1, s x * g x ∂haar1).re =
        ∫ x : Circle1, (s x * g x).re ∂haar1 := by
      simpa using (Complex.reCLM.integral_comp_comm hint_sg).symm
    rw [hcomm] at hre
    simpa only [hsg_re] using hre
  have hint_nn : Integrable (fun x => ‖g x‖ ^ 2 / (1 + ‖g x‖)) haar1 :=
    hint_sg.re.congr (Filter.Eventually.of_forall fun x => hsg_re x)
  have hae_zero : (fun x => ‖g x‖ ^ 2 / (1 + ‖g x‖)) =ᵐ[haar1] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => div_nonneg (sq_nonneg _) (by positivity)) hint_nn).mp hint_re
  filter_upwards [hae_zero] with x hx
  change ‖g x‖ ^ 2 / (1 + ‖g x‖) = 0 at hx
  have hden_ne : 1 + ‖g x‖ ≠ 0 := by positivity
  have hsq0 : ‖g x‖ ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right hden_ne
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- If all nonzero Fourier coefficients of `g ∈ L¹(Circle1)` vanish, `g` equals its 0-th mode a.e. -/
lemma ae_eq_const_of_fourierCoeff_ne_zero {g : Circle1 → ℂ} (hg : Integrable g haar1)
    (hfour : ∀ n : ℤ, n ≠ 0 → fourierCoeff g n = 0) :
    g =ᵐ[haar1] fun _ => fourierCoeff g 0 := by
  let c : ℂ := fourierCoeff g 0
  have hdiff_int : Integrable (fun x => g x - c) haar1 := hg.sub (integrable_const c)
  have hdiff_four : ∀ n : ℤ, fourierCoeff (fun x => g x - c) n = 0 := by
    intro n
    have hsub : (fun x : Circle1 => g x - c) = g + (fun _ => -c) := by
      ext x; simp [sub_eq_add_neg]
    have hadd := congrFun (fourierCoeff.add hg (integrable_const (-c))) n
    rw [hsub, hadd, Pi.add_apply, fourierCoeff_const_circle1]
    by_cases hn : n = 0
    · subst hn; simp [c]
    · simp [hn, hfour n hn]
  filter_upwards [ae_eq_zero_of_fourierCoeff_eq_zero hdiff_int hdiff_four] with x hx
  exact sub_eq_zero.mp hx

/-- Essentially bounded analytic scalar function on `Circle1` (`fourierCoeff f m = 0` for `m < 0`). -/
def IsBoundedAnalytic (f : Circle1 → ℂ) : Prop :=
  AEStronglyMeasurable f haar1 ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂haar1, ‖f x‖ ≤ B) ∧
  (∀ m : ℤ, m < 0 → fourierCoeff f m = 0)

/-- Essentially bounded co-analytic scalar function on `Circle1` (`fourierCoeff f m = 0` for `m > 0`). -/
def IsBoundedCoanalytic (f : Circle1 → ℂ) : Prop :=
  AEStronglyMeasurable f haar1 ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂haar1, ‖f x‖ ≤ B) ∧
  (∀ m : ℤ, 0 < m → fourierCoeff f m = 0)

lemma IsBoundedAnalytic.memLp_two {f : Circle1 → ℂ} (hf : IsBoundedAnalytic f) :
    MemLp f 2 haar1 := by
  rcases hf.2.1 with ⟨B, _, hB⟩
  exact MemLp.of_bound hf.1 B hB

lemma IsBoundedAnalytic.integrable {f : Circle1 → ℂ} (hf : IsBoundedAnalytic f) :
    Integrable f haar1 :=
  (hf.memLp_two).integrable one_le_two

lemma IsBoundedCoanalytic.memLp_two {f : Circle1 → ℂ} (hf : IsBoundedCoanalytic f) :
    MemLp f 2 haar1 := by
  rcases hf.2.1 with ⟨B, _, hB⟩
  exact MemLp.of_bound hf.1 B hB

lemma IsBoundedCoanalytic.integrable {f : Circle1 → ℂ} (hf : IsBoundedCoanalytic f) :
    Integrable f haar1 :=
  (hf.memLp_two).integrable one_le_two

lemma isBoundedAnalytic_const (c : ℂ) : IsBoundedAnalytic (fun _ => c) := by
  refine ⟨aestronglyMeasurable_const,
    ⟨‖c‖, norm_nonneg c, Filter.Eventually.of_forall fun _ => le_rfl⟩, ?_⟩
  intro m hm
  rw [fourierCoeff_const_circle1]
  simp [ne_of_lt hm]

lemma isBoundedCoanalytic_const (c : ℂ) : IsBoundedCoanalytic (fun _ => c) := by
  refine ⟨aestronglyMeasurable_const,
    ⟨‖c‖, norm_nonneg c, Filter.Eventually.of_forall fun _ => le_rfl⟩, ?_⟩
  intro m hm
  rw [fourierCoeff_const_circle1]
  simp [ne_of_gt hm]

lemma IsBoundedAnalytic.add {f g : Circle1 → ℂ}
    (hf : IsBoundedAnalytic f) (hg : IsBoundedAnalytic g) :
    IsBoundedAnalytic (fun x => f x + g x) := by
  rcases hf.2.1 with ⟨Bf, hBf0, hBf⟩
  rcases hg.2.1 with ⟨Bg, hBg0, hBg⟩
  refine ⟨hf.1.add hg.1, ⟨Bf + Bg, add_nonneg hBf0 hBg0, ?_⟩, fun m hm => ?_⟩
  · filter_upwards [hBf, hBg] with x hxf hxg
    exact le_trans (norm_add_le _ _) (add_le_add hxf hxg)
  · change fourierCoeff (f + g) m = 0
    have hadd := congrFun (fourierCoeff.add hf.integrable hg.integrable) m
    rw [hadd, Pi.add_apply, hf.2.2 m hm, hg.2.2 m hm, add_zero]

lemma IsBoundedCoanalytic.add {f g : Circle1 → ℂ}
    (hf : IsBoundedCoanalytic f) (hg : IsBoundedCoanalytic g) :
    IsBoundedCoanalytic (fun x => f x + g x) := by
  rcases hf.2.1 with ⟨Bf, hBf0, hBf⟩
  rcases hg.2.1 with ⟨Bg, hBg0, hBg⟩
  refine ⟨hf.1.add hg.1, ⟨Bf + Bg, add_nonneg hBf0 hBg0, ?_⟩, fun m hm => ?_⟩
  · filter_upwards [hBf, hBg] with x hxf hxg
    exact le_trans (norm_add_le _ _) (add_le_add hxf hxg)
  · change fourierCoeff (f + g) m = 0
    have hadd := congrFun (fourierCoeff.add hf.integrable hg.integrable) m
    rw [hadd, Pi.add_apply, hf.2.2 m hm, hg.2.2 m hm, add_zero]

lemma IsBoundedAnalytic.const_mul {f : Circle1 → ℂ} (c : ℂ) (hf : IsBoundedAnalytic f) :
    IsBoundedAnalytic (fun x => c * f x) := by
  rcases hf.2.1 with ⟨B, hB0, hB⟩
  refine ⟨aestronglyMeasurable_const.mul hf.1,
    ⟨‖c‖ * B, mul_nonneg (norm_nonneg c) hB0, ?_⟩, fun m hm => ?_⟩
  · filter_upwards [hB] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)
  · rw [fourierCoeff.const_mul, hf.2.2 m hm, mul_zero]

lemma isBoundedAnalytic_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Circle1 → ℂ}
    (hf : ∀ i ∈ s, IsBoundedAnalytic (f i)) :
    IsBoundedAnalytic (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedAnalytic_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Parseval `L²` inner product expansion on `Circle1`:
    `∫ conj(u x) * v x ∂haar1 = ∑' n : ℤ, conj(fourierCoeff u n) * fourierCoeff v n`. -/
lemma l2_inner_hasSum_fourier {u v : Circle1 → ℂ}
    (hu : MemLp u 2 haar1) (hv : MemLp v 2 haar1) :
    HasSum (fun n : ℤ => star (fourierCoeff u n) * fourierCoeff v n)
      (∫ x : Circle1, star (u x) * v x ∂haar1) := by
  let u2 : Lp ℂ 2 haar1 := hu.toLp u
  let v2 : Lp ℂ 2 haar1 := hv.toLp v
  have hsum_u := @hasSum_fourier_series_L2 (1 : ℝ) instFactZeroLtOne u2
  have hcont : Continuous (fun w : Lp ℂ 2 haar1 => ⟪w, v2⟫) :=
    continuous_id.inner continuous_const
  have hadd : ∀ w₁ w₂ : Lp ℂ 2 haar1, ⟪w₁ + w₂, v2⟫ = ⟪w₁, v2⟫ + ⟪w₂, v2⟫ :=
    fun w₁ w₂ => inner_add_left w₁ w₂ v2
  let φ : Lp ℂ 2 haar1 →+ ℂ :=
    { toFun := fun w => ⟪w, v2⟫
      map_zero' := inner_zero_left v2
      map_add' := hadd }
  have hpaired := hsum_u.map φ hcont
  have hgoal_val : ⟪u2, v2⟫ = ∫ x : Circle1, star (u x) * v x ∂haar1 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
    rw [hxu, hxv]
    simp [mul_comm]
  have hterm : ∀ n : ℤ,
      φ (fourierCoeff (u2 : Circle1 → ℂ) n • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n) =
      star (fourierCoeff u n) * fourierCoeff v n := by
    intro n
    change ⟪fourierCoeff (u2 : Circle1 → ℂ) n • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n, v2⟫ = _
    rw [inner_smul_left]
    have hcu : fourierCoeff (u2 : Circle1 → ℂ) n = fourierCoeff u n :=
      congrFun (fourierCoeff_congr_ae hu.coeFn_toLp) n
    have hcv : ⟪@fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n, v2⟫ = fourierCoeff v n := by
      have hrepr := @fourierBasis_repr (1 : ℝ) instFactZeroLtOne v2 n
      rw [HilbertBasis.repr_apply_apply, coe_fourierBasis] at hrepr
      rw [hrepr]
      exact congrFun (fourierCoeff_congr_ae hv.coeFn_toLp) n
    rw [hcu, hcv, RCLike.star_def]
  have hφ_u2 : φ u2 = ∫ x : Circle1, star (u x) * v x ∂haar1 := hgoal_val
  have hfn : (⇑φ ∘ fun n : ℤ =>
      fourierCoeff (u2 : Circle1 → ℂ) n • @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ n) =
      fun n : ℤ => star (fourierCoeff u n) * fourierCoeff v n :=
    funext hterm
  rwa [hfn, hφ_u2] at hpaired

/-- Strictly positive-frequency `L²` function is orthogonal to every co-analytic `L²` function! -/
lemma integral_conj_posFreq_mul_coanalytic {δ ψ : Circle1 → ℂ}
    (hδ : MemLp δ 2 haar1) (hψ : MemLp ψ 2 haar1)
    (hδ_pos : ∀ m : ℤ, m ≤ 0 → fourierCoeff δ m = 0)
    (hψ_co : ∀ m : ℤ, 0 < m → fourierCoeff ψ m = 0) :
    ∫ x : Circle1, star (δ x) * ψ x ∂haar1 = 0 := by
  have hs := l2_inner_hasSum_fourier hδ hψ
  have hzero : (fun n : ℤ => star (fourierCoeff δ n) * fourierCoeff ψ n) = fun _ => 0 := by
    ext n
    rcases le_or_gt n 0 with hn | hn
    · simp [hδ_pos n hn]
    · simp [hψ_co n hn]
  rw [hzero] at hs
  exact hs.unique hasSum_zero

/-- Pointwise product of two bounded analytic functions on `Circle1` is bounded analytic,
    and its 0-th Fourier coefficient is the product of their 0-th Fourier coefficients! -/
lemma IsBoundedAnalytic.mul {f g : Circle1 → ℂ}
    (hf : IsBoundedAnalytic f) (hg : IsBoundedAnalytic g) :
    IsBoundedAnalytic (fun x => f x * g x) ∧
    fourierCoeff (fun x => f x * g x) 0 = fourierCoeff f 0 * fourierCoeff g 0 := by
  rcases hf.2.1 with ⟨Bf, hBf0, hBf⟩
  rcases hg.2.1 with ⟨Bg, hBg0, hBg⟩
  have hmeas : AEStronglyMeasurable (fun x => f x * g x) haar1 := hf.1.mul hg.1
  have hbound : ∀ᵐ x ∂haar1, ‖f x * g x‖ ≤ Bf * Bg := by
    filter_upwards [hBf, hBg] with x hxf hxg
    rw [norm_mul]
    exact mul_le_mul hxf hxg (norm_nonneg _) hBf0
  have hmode : ∀ m : ℤ, m ≤ 0 →
      fourierCoeff (fun x => f x * g x) m =
        if m = 0 then fourierCoeff f 0 * fourierCoeff g 0 else 0 := by
    intro m hm
    let u : Circle1 → ℂ := fun x => star (f x)
    let v : Circle1 → ℂ := fun x => fourier (-m) x * g x
    have hu : MemLp u 2 haar1 := by
      refine MemLp.of_bound (continuous_star.comp_aestronglyMeasurable hf.1) Bf ?_
      filter_upwards [hBf] with x hx; simpa [u] using hx
    have hv : MemLp v 2 haar1 := by
      refine MemLp.of_bound (((fourier (-m)).continuous.aestronglyMeasurable).mul hg.1) Bg ?_
      filter_upwards [hBg] with x hx
      unfold v
      rw [norm_mul]
      have hfn : ‖fourier (-m) x‖ = 1 := by
        rw [fourier_apply]
        exact Circle.norm_coe _
      rw [hfn, one_mul]; exact hx
    have hint_eq : ∫ x : Circle1, star (u x) * v x ∂haar1 =
        fourierCoeff (fun x => f x * g x) m := by
      simp only [u, v, star_star, fourierCoeff, smul_eq_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
    have hcu : ∀ n : ℤ, fourierCoeff u n = star (fourierCoeff f (-n)) := by
      intro n
      simp only [fourierCoeff, u, smul_eq_mul]
      have hconj : star (∫ x : Circle1, fourier n x * f x ∂haar1) =
          ∫ x : Circle1, star (fourier n x * f x) ∂haar1 := by
        simpa [RCLike.star_def] using
          (integral_conj (μ := haar1) (f := fun x => fourier n x * f x)).symm
      rw [neg_neg, hconj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [star_mul', RCLike.star_def, ← fourier_neg]
    have hcv : ∀ n : ℤ, fourierCoeff v n = fourierCoeff g (n + m) := by
      intro n
      simp only [fourierCoeff, v, smul_eq_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← mul_assoc, ← fourier_add]
      have : -n + -m = -(n + m) := by ring
      rw [this]
    have hs := l2_inner_hasSum_fourier hu hv
    rw [hint_eq] at hs
    simp_rw [hcu, hcv, star_star] at hs
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      simp_rw [add_zero] at hs
      have hsingle : (fun n : ℤ => fourierCoeff f (-n) * fourierCoeff g n) =
          fun n : ℤ => if n = 0 then fourierCoeff f 0 * fourierCoeff g 0 else 0 := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0; simp
        · simp only [hn0, ↓reduceIte]
          rcases lt_or_gt_of_ne hn0 with hlt | hgt
          · simp [hg.2.2 n hlt]
          · simp [hf.2.2 (-n) (by omega)]
      rw [hsingle] at hs
      exact hs.unique (hasSum_ite_eq 0 (fourierCoeff f 0 * fourierCoeff g 0))
    · simp only [hm0, ↓reduceIte]
      have hzero : (fun n : ℤ => fourierCoeff f (-n) * fourierCoeff g (n + m)) = fun _ => 0 := by
        ext n
        rcases lt_or_ge (-n) 0 with hfn | hfn
        · simp [hf.2.2 (-n) hfn]
        · have hgn : n + m < 0 := by omega
          simp [hg.2.2 (n + m) hgn]
      rw [hzero] at hs
      exact hs.unique hasSum_zero
  refine ⟨⟨hmeas, ⟨Bf * Bg, mul_nonneg hBf0 hBg0, hbound⟩, fun m hm => ?_⟩, ?_⟩
  · have h := hmode m (le_of_lt hm)
    simpa [ne_of_lt hm] using h
  · simpa using hmode 0 le_rfl

lemma fourierCoeff_star (f : Circle1 → ℂ) (n : ℤ) :
    fourierCoeff (fun x => star (f x)) n = star (fourierCoeff f (-n)) := by
  simp only [fourierCoeff, smul_eq_mul]
  have hconj : star (∫ x : Circle1, fourier (- -n) x * f x ∂haar1) =
      ∫ x : Circle1, star (fourier (- -n) x * f x) ∂haar1 := by
    simpa [RCLike.star_def] using
      (integral_conj (μ := haar1) (f := fun x => fourier (- -n) x * f x)).symm
  rw [hconj, neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  simp only [star_mul', RCLike.star_def, ← fourier_neg]

lemma isBoundedAnalytic_iff_star_coanalytic (f : Circle1 → ℂ) :
    IsBoundedCoanalytic f ↔ IsBoundedAnalytic (fun x => star (f x)) := by
  constructor
  · intro hf
    rcases hf.2.1 with ⟨B, hB0, hB⟩
    refine ⟨continuous_star.comp_aestronglyMeasurable hf.1, ⟨B, hB0, ?_⟩, fun m hm => ?_⟩
    · filter_upwards [hB] with x hx; simpa using hx
    · rw [fourierCoeff_star, hf.2.2 (-m) (by omega), star_zero]
  · intro hf
    rcases hf.2.1 with ⟨B, hB0, hB⟩
    have hf' : f = fun x => star (star (f x)) := by ext x; simp
    refine ⟨by rw [hf']; exact continuous_star.comp_aestronglyMeasurable hf.1,
      ⟨B, hB0, ?_⟩, fun m hm => ?_⟩
    · filter_upwards [hB] with x hx; simpa using hx
    · have h0 := hf.2.2 (-m) (by omega)
      rw [fourierCoeff_star, neg_neg] at h0
      exact star_eq_zero.mp h0

/-- Pointwise product of two bounded co-analytic functions on `Circle1` is bounded co-analytic,
    and its 0-th Fourier coefficient is the product of their 0-th Fourier coefficients! -/
lemma IsBoundedCoanalytic.mul {f g : Circle1 → ℂ}
    (hf : IsBoundedCoanalytic f) (hg : IsBoundedCoanalytic g) :
    IsBoundedCoanalytic (fun x => f x * g x) ∧
    fourierCoeff (fun x => f x * g x) 0 = fourierCoeff f 0 * fourierCoeff g 0 := by
  have hfs := (isBoundedAnalytic_iff_star_coanalytic f).mp hf
  have hgs := (isBoundedAnalytic_iff_star_coanalytic g).mp hg
  have hprod := hfs.mul hgs
  have hco : IsBoundedCoanalytic (fun x => f x * g x) := by
    rw [isBoundedAnalytic_iff_star_coanalytic]
    simpa only [star_mul'] using hprod.1
  have h0 : fourierCoeff (fun x => f x * g x) 0 = fourierCoeff f 0 * fourierCoeff g 0 := by
    have hs0 := hprod.2
    have hfg_star : (fun x : Circle1 => star (f x) * star (g x)) =
        fun x => star (f x * g x) := by ext x; simp [star_mul']
    rw [hfg_star, fourierCoeff_star, fourierCoeff_star, fourierCoeff_star, neg_zero,
      ← star_mul'] at hs0
    exact star_injective hs0
  exact ⟨hco, h0⟩

/-! ## 2. Bounded `L²` Multiplication & 1D Scalar Step-Weight Szegő Trial Function -/

lemma l2_norm_sq_eq_integral (u : Lp ℂ 2 haar1) :
    ‖u‖ ^ 2 = ∫ x : Circle1, ‖(u : Circle1 → ℂ) x‖ ^ 2 ∂haar1 := by
  have h1 : (⟪u, u⟫).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, MeasureTheory.L2.inner_def]
  have hint : Integrable (fun x : Circle1 => ⟪(u : Circle1 → ℂ) x, (u : Circle1 → ℂ) x⟫) haar1 :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u
  have hre : (∫ x : Circle1, ⟪(u : Circle1 → ℂ) x, (u : Circle1 → ℂ) x⟫ ∂haar1).re =
      ∫ x : Circle1, (⟪(u : Circle1 → ℂ) x, (u : Circle1 → ℂ) x⟫).re ∂haar1 := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma memLp_two_mul_of_bdd {m : Circle1 → ℂ} (hm : AEStronglyMeasurable m haar1)
    {B : ℝ} (hm_bdd : ∀ x : Circle1, ‖m x‖ ≤ B) (u : Lp ℂ 2 haar1) :
    MemLp (fun x => m x * (u : Circle1 → ℂ) x) 2 haar1 :=
  (Lp.memLp u).of_le_mul (hm.mul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bdd x) (norm_nonneg _))

/-- Continuous linear multiplication operator `u ↦ m * u` on `Lp ℂ 2 haar1` for a pointwise
    bounded measurable multiplier `m : Circle1 → ℂ`. -/
def mulL2 (m : Circle1 → ℂ) (hm : AEStronglyMeasurable m haar1)
    (B : ℝ) (hB0 : 0 ≤ B) (hm_bdd : ∀ x : Circle1, ‖m x‖ ≤ B) :
    Lp ℂ 2 haar1 →L[ℂ] Lp ℂ 2 haar1 :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_two_mul_of_bdd hm hm_bdd u).toLp _
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_two_mul_of_bdd hm hm_bdd (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_mul_of_bdd hm hm_bdd u).toLp _)
            ((memLp_two_mul_of_bdd hm hm_bdd v).toLp _),
          (memLp_two_mul_of_bdd hm hm_bdd u).coeFn_toLp,
          (memLp_two_mul_of_bdd hm hm_bdd v).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_two_mul_of_bdd hm hm_bdd (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_mul_of_bdd hm hm_bdd u).toLp _),
          (memLp_two_mul_of_bdd hm hm_bdd u).coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    B
    (fun u => by
      let v : Lp ℂ 2 haar1 := (memLp_two_mul_of_bdd hm hm_bdd u).toLp _
      change ‖v‖ ≤ B * ‖u‖
      have hsq : ‖v‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
        rw [l2_norm_sq_eq_integral v, mul_pow, l2_norm_sq_eq_integral u, ← integral_const_mul]
        have hu_int : Integrable (fun x : Circle1 => ‖(u : Circle1 → ℂ) x‖ ^ 2) haar1 := by
          have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u).re
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        refine integral_mono_ae
          (by
            have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v v).re
            refine h.congr (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [inner_self_eq_norm_sq_to_K]; norm_cast)
          (hu_int.const_mul _) ?_
        filter_upwards [(memLp_two_mul_of_bdd hm hm_bdd u).coeFn_toLp] with x hxv
        rw [hxv, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hm_bdd x) 2) (sq_nonneg _)
      have hBu_nn : 0 ≤ B * ‖u‖ := mul_nonneg hB0 (norm_nonneg u)
      nlinarith [norm_nonneg v])

lemma mulL2_coeFn (m : Circle1 → ℂ) (hm : AEStronglyMeasurable m haar1)
    (B : ℝ) (hB0 : 0 ≤ B) (hm_bdd : ∀ x : Circle1, ‖m x‖ ≤ B) (u : Lp ℂ 2 haar1) :
    (mulL2 m hm B hB0 hm_bdd u : Circle1 → ℂ) =ᵐ[haar1] fun x => m x * (u : Circle1 → ℂ) x :=
  (memLp_two_mul_of_bdd hm hm_bdd u).coeFn_toLp

/-- Piecewise-constant scalar step weight `w_c(t) = c` on `[0, 1/2)` and `1` on `[1/2, 1)`. -/
def scalarStepWeight (c : ℝ) : Circle1 → ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t => if t < (1 / 2 : ℝ) then c else 1)

lemma scalarStepWeight_bounds (c : ℝ) (x : Circle1) :
    min c 1 ≤ scalarStepWeight c x ∧ scalarStepWeight c x ≤ max c 1 := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  unfold scalarStepWeight
  rw [AddCircle.liftIco_coe_apply ht']
  by_cases hlt : t < (1 / 2 : ℝ)
  · simp only [hlt, ↓reduceIte]; exact ⟨min_le_left c 1, le_max_left c 1⟩
  · simp only [hlt, ↓reduceIte]; exact ⟨min_le_right c 1, le_max_right c 1⟩

lemma scalarStepWeight_pos {c : ℝ} (hc : 0 < c) (x : Circle1) :
    0 < scalarStepWeight c x :=
  lt_of_lt_of_le (lt_min hc zero_lt_one) (scalarStepWeight_bounds c x).1

lemma measurable_scalarStepWeight (c : ℝ) : Measurable (scalarStepWeight c) :=
  measurable_liftIco1 (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- Exact pointwise half-period functional equation: `w_c(x + 1/2) * w_c(x) = c` for ALL `x : Circle1`! -/
lemma scalarStepWeight_shift_half (c : ℝ) (x : Circle1) :
    scalarStepWeight c (x + (((1 / 2 : ℝ)) : Circle1)) * scalarStepWeight c x = c := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  unfold scalarStepWeight
  rw [AddCircle.liftIco_coe_apply ht']
  by_cases hlt : t < (1 / 2 : ℝ)
  · have hshift_mem : (t + 1 / 2) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by linarith [ht'.1], by linarith⟩
    have hcoe : (t : Circle1) + (((1 / 2 : ℝ)) : Circle1) = (((t + 1 / 2 : ℝ)) : Circle1) :=
      (QuotientAddGroup.mk_add _ t (1 / 2)).symm
    rw [hcoe, AddCircle.liftIco_coe_apply hshift_mem]
    have hnot : ¬ (t + 1 / 2 < (1 / 2 : ℝ)) := by linarith [ht'.1]
    simp only [hlt, hnot, ↓reduceIte, one_mul]
  · have hshift_mem : (t - 1 / 2) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by linarith, by linarith [ht'.2]⟩
    have hcoe : (t : Circle1) + (((1 / 2 : ℝ)) : Circle1) = (((t - 1 / 2 : ℝ)) : Circle1) := by
      rw [← QuotientAddGroup.mk_add _ t (1 / 2)]
      have hper : t + 1 / 2 = (t - 1 / 2) + (1 : ℝ) := by ring
      rw [hper, AddCircle.coe_add_period (1 : ℝ) (t - 1 / 2)]
    rw [hcoe, AddCircle.liftIco_coe_apply hshift_mem]
    have hlt2 : t - 1 / 2 < (1 / 2 : ℝ) := by linarith [ht'.2]
    simp only [hlt, hlt2, ↓reduceIte, mul_one]

/-- Strictly positive-frequency closed subspace `{g ∈ L²(Circle1) | ∀ m ≤ 0, ĝ(m) = 0}`. -/
def posFreqSubmodule1 : Submodule ℂ (Lp ℂ 2 haar1) where
  carrier := {g | ∀ m : ℤ, m ≤ 0 → (@fourierBasis (1 : ℝ) instFactZeroLtOne).repr g m = 0}
  add_mem' := fun {_a _b} ha hb m hm => by simp [map_add, ha m hm, hb m hm]
  zero_mem' := fun m _ => by simp
  smul_mem' := fun c {_a} ha m hm => by simp [map_smul, ha m hm]

lemma isClosed_posFreqSubmodule1 : IsClosed (posFreqSubmodule1 : Set (Lp ℂ 2 haar1)) := by
  have heq : (posFreqSubmodule1 : Set (Lp ℂ 2 haar1)) =
      ⋂ (m : ℤ) (_ : m ≤ 0),
        {g : Lp ℂ 2 haar1 | (@fourierBasis (1 : ℝ) instFactZeroLtOne).repr g m = 0} := by
    ext g; simp [posFreqSubmodule1]
  rw [heq]
  refine isClosed_iInter fun m => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun g : Lp ℂ 2 haar1 =>
      (@fourierBasis (1 : ℝ) instFactZeroLtOne).repr g m) := by
    simp_rw [HilbertBasis.repr_apply_apply]
    exact continuous_const.inner continuous_id
  exact isClosed_eq hcont continuous_const

lemma mem_posFreqSubmodule1_iff (g : Lp ℂ 2 haar1) :
    g ∈ posFreqSubmodule1 ↔ ∀ m : ℤ, m ≤ 0 → fourierCoeff (g : Circle1 → ℂ) m = 0 := by
  change (∀ m : ℤ, m ≤ 0 → (@fourierBasis (1 : ℝ) instFactZeroLtOne).repr g m = 0) ↔ _
  simp only [fourierBasis_repr]

/-- 1D Szegő Step-Weight Trial Theorem via `starProjection` + Helson–Lowdenslager + 6-line
    half-period shift (`w_c(x + 1/2) w_c(x) = c`, ZERO Möbius/log/truncation machinery!). -/
theorem exists_bounded_analytic_scalar_step {c : ℝ} (hc : 0 < c) :
    ∃ f : Circle1 → ℂ, IsBoundedAnalytic f ∧ fourierCoeff f 0 = 1 ∧
      (∫ x : Circle1, ‖f x‖ ^ 2 * scalarStepWeight c x ∂haar1) ≤ Real.sqrt c := by
  let s : Circle1 → ℂ := fun x => ((Real.sqrt (scalarStepWeight c x) : ℝ) : ℂ)
  let sinv : Circle1 → ℂ := fun x => (((Real.sqrt (scalarStepWeight c x))⁻¹ : ℝ) : ℂ)
  have hs_meas : AEStronglyMeasurable s haar1 :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_scalarStepWeight c))).aestronglyMeasurable
  have hsinv_meas : AEStronglyMeasurable sinv haar1 :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_inv.comp
        (Real.continuous_sqrt.measurable.comp (measurable_scalarStepWeight c)))).aestronglyMeasurable
  let Bs : ℝ := Real.sqrt (max c 1)
  let Bsinv : ℝ := (Real.sqrt (min c 1))⁻¹
  have hBs0 : 0 ≤ Bs := Real.sqrt_nonneg _
  have hBsinv0 : 0 ≤ Bsinv := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs_bdd : ∀ x : Circle1, ‖s x‖ ≤ Bs := fun x => by
    simp only [s, Bs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (scalarStepWeight_bounds c x).2
  have hsinv_bdd : ∀ x : Circle1, ‖sinv x‖ ≤ Bsinv := fun x => by
    have hmin_pos : 0 < Real.sqrt (min c 1) := Real.sqrt_pos.mpr (lt_min hc zero_lt_one)
    simp only [sinv, Bsinv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ hmin_pos (Real.sqrt_le_sqrt (scalarStepWeight_bounds c x).1)
  let Ms : Lp ℂ 2 haar1 →L[ℂ] Lp ℂ 2 haar1 := mulL2 s hs_meas Bs hBs0 hs_bdd
  let Msinv : Lp ℂ 2 haar1 →L[ℂ] Lp ℂ 2 haar1 := mulL2 sinv hsinv_meas Bsinv hBsinv0 hsinv_bdd
  have hss_inv : ∀ x : Circle1, sinv x * s x = 1 := fun x => by
    simp only [s, sinv, ← Complex.ofReal_mul]
    have hpos : 0 < Real.sqrt (scalarStepWeight c x) :=
      Real.sqrt_pos.mpr (scalarStepWeight_pos hc x)
    rw [inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
  have hs_inv_s : ∀ x : Circle1, s x * sinv x = 1 := fun x => by
    rw [mul_comm, hss_inv x]
  have hM_left : ∀ u : Lp ℂ 2 haar1, Msinv (Ms u) = u := fun u => by
    rw [Lp.ext_iff]
    filter_upwards [mulL2_coeFn sinv hsinv_meas Bsinv hBsinv0 hsinv_bdd (Ms u),
      mulL2_coeFn s hs_meas Bs hBs0 hs_bdd u] with x hx1 hx2
    rw [hx1, hx2, ← mul_assoc, hss_inv x, one_mul]
  have hM_right : ∀ u : Lp ℂ 2 haar1, Ms (Msinv u) = u := fun u => by
    rw [Lp.ext_iff]
    filter_upwards [mulL2_coeFn s hs_meas Bs hBs0 hs_bdd (Msinv u),
      mulL2_coeFn sinv hsinv_meas Bsinv hBsinv0 hsinv_bdd u] with x hx1 hx2
    rw [hx1, hx2, ← mul_assoc, hs_inv_s x, one_mul]
  let K1 : Submodule ℂ (Lp ℂ 2 haar1) := posFreqSubmodule1.comap Msinv.toLinearMap
  have hK1_closed : IsClosed (K1 : Set (Lp ℂ 2 haar1)) :=
    isClosed_posFreqSubmodule1.preimage Msinv.continuous
  have : CompleteSpace K1 := hK1_closed.completeSpace_coe
  let oneLp : Lp ℂ 2 haar1 := (memLp_const (1 : ℂ)).toLp (fun _ => 1)
  let pLp : Lp ℂ 2 haar1 := K1.starProjection (Ms oneLp)
  have hp_mem : pLp ∈ K1 := K1.starProjection_apply_mem (Ms oneLp)
  let hLp : Lp ℂ 2 haar1 := Msinv pLp
  have hh_pos : hLp ∈ posFreqSubmodule1 := hp_mem
  let fLp : Lp ℂ 2 haar1 := oneLp - hLp
  have hMs_f : Ms fLp = Ms oneLp - pLp := by
    simp only [fLp, map_sub, hLp, hM_right]
  have horth : ∀ g ∈ posFreqSubmodule1, ⟪Ms g, Ms fLp⟫ = 0 := by
    intro g hg
    have hgK : Ms g ∈ K1 := by
      change Msinv (Ms g) ∈ posFreqSubmodule1
      rwa [hM_left]
    rw [hMs_f, ← inner_eq_zero_symm]
    exact K1.starProjection_inner_eq_zero (Ms oneLp) (Ms g) hgK
  let f : Circle1 → ℂ := (fLp : Circle1 → ℂ)
  let ψ : Circle1 → ℂ := fun x => ((scalarStepWeight c x : ℝ) : ℂ) * f x
  have hf_memLp : MemLp f 2 haar1 := Lp.memLp fLp
  have hf_int : Integrable f haar1 := hf_memLp.integrable one_le_two
  have hψ_memLp : MemLp ψ 2 haar1 :=
    hf_memLp.of_le_mul (c := max c 1)
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_scalarStepWeight c)).aestronglyMeasurable.mul hf_memLp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        have hw_nn : 0 ≤ scalarStepWeight c x := le_of_lt (scalarStepWeight_pos hc x)
        simp only [ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_right (scalarStepWeight_bounds c x).2 (norm_nonneg _))
  -- Mode properties of `f`:
  have hf_mode_le : ∀ m : ℤ, m ≤ 0 → fourierCoeff f m = if m = 0 then 1 else 0 := by
    intro m hm
    have hcoe : f =ᵐ[haar1] fun x => (1 : ℂ) - (hLp : Circle1 → ℂ) x := by
      filter_upwards [Lp.coeFn_sub oneLp hLp, (memLp_const (1 : ℂ)).coeFn_toLp] with x hx1 hx2
      dsimp only [f]; rw [hx1, Pi.sub_apply, hx2]
    rw [congrFun (fourierCoeff_congr_ae hcoe) m]
    have hsub : (fun x : Circle1 => (1 : ℂ) - (hLp : Circle1 → ℂ) x) =
        (fun _ => (1 : ℂ)) + (fun x => -((hLp : Circle1 → ℂ) x)) := by
      ext x; simp [sub_eq_add_neg]
    have hh_int : Integrable (fun x => -((hLp : Circle1 → ℂ) x)) haar1 :=
      ((Lp.memLp hLp).integrable one_le_two).neg
    rw [hsub, congrFun (fourierCoeff.add (integrable_const 1) hh_int) m,
      Pi.add_apply, fourierCoeff_const_circle1]
    have hneg_four : fourierCoeff (fun x => -((hLp : Circle1 → ℂ) x)) m = 0 := by
      have : (fun x : Circle1 => -((hLp : Circle1 → ℂ) x)) =
          fun x => (-1 : ℂ) * (hLp : Circle1 → ℂ) x := by ext x; ring
      rw [this, fourierCoeff.const_mul, (mem_posFreqSubmodule1_iff hLp).mp hh_pos m hm, mul_zero]
    rw [hneg_four, add_zero]
  have hf_zero : fourierCoeff f 0 = 1 := by simpa using hf_mode_le 0 le_rfl
  have hf_neg : ∀ m : ℤ, m < 0 → fourierCoeff f m = 0 := fun m hm => by
    simpa [ne_of_lt hm] using hf_mode_le m (le_of_lt hm)
  -- Express `⟪Ms g, Ms fLp⟫` as `∫ star (g x) * ψ x ∂haar1`:
  have hinner_Ms : ∀ g : Lp ℂ 2 haar1,
      ⟪Ms g, Ms fLp⟫ = ∫ x : Circle1, star ((g : Circle1 → ℂ) x) * ψ x ∂haar1 := by
    intro g
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulL2_coeFn s hs_meas Bs hBs0 hs_bdd g,
      mulL2_coeFn s hs_meas Bs hBs0 hs_bdd fLp] with x hxg hxf
    rw [hxg, hxf]
    have hs2 : (starRingEnd ℂ) (s x) * s x = ((scalarStepWeight c x : ℝ) : ℂ) := by
      simp only [s, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Real.mul_self_sqrt (le_of_lt (scalarStepWeight_pos hc x))]
    simp only [RCLike.inner_apply, RCLike.star_def, map_mul, ψ]
    linear_combination (starRingEnd ℂ) ((g : Circle1 → ℂ) x) * f x * hs2
  -- Co-analyticity of `ψ = w_c * f`:
  have hψ_co : ∀ m : ℤ, 0 < m → fourierCoeff ψ m = 0 := by
    intro m hm
    let gm : Lp ℂ 2 haar1 := @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ m
    have hgm_pos : gm ∈ posFreqSubmodule1 := by
      rw [mem_posFreqSubmodule1_iff]
      intro n hn
      rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
      have horth_f := @orthonormal_fourier (1 : ℝ) instFactZeroLtOne
      rw [orthonormal_iff_ite] at horth_f
      rw [horth_f n m]
      have hnm : n ≠ m := by omega
      simp [hnm]
    have h0 := horth gm hgm_pos
    rw [hinner_Ms gm] at h0
    rw [← h0]
    simp only [fourierCoeff, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 m] with x hx
    rw [hx, RCLike.star_def, ← fourier_neg]
  -- Define `γ = ‖Ms fLp‖^2 = ∫ ‖f x‖^2 * w_c(x) ∂haar1`:
  let γ : ℝ := ∫ x : Circle1, ‖f x‖ ^ 2 * scalarStepWeight c x ∂haar1
  have hMs_f_inner : ⟪Ms fLp, Ms fLp⟫ = ((γ : ℝ) : ℂ) := by
    rw [hinner_Ms fLp]
    have hint_fψ : Integrable (fun x : Circle1 => ‖f x‖ ^ 2 * scalarStepWeight c x) haar1 := by
      have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (Ms fLp) (Ms fLp)).re
      refine h.congr ?_
      filter_upwards [mulL2_coeFn s hs_meas Bs hBs0 hs_bdd fLp] with x hxf
      rw [hxf, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [norm_mul, mul_pow]
      simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (scalarStepWeight_pos hc x))]
      ring
    have hγ_ofR : ((γ : ℝ) : ℂ) =
        ∫ x : Circle1, (((‖f x‖ ^ 2 * scalarStepWeight c x : ℝ)) : ℂ) ∂haar1 := by
      simpa [γ] using (Complex.ofRealCLM.integral_comp_comm hint_fψ).symm
    rw [hγ_ofR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ψ]
    have hconj_f : star (f x) * f x = (((‖f x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star (f x) * (((scalarStepWeight c x : ℝ) : ℂ) * f x)
        = (star (f x) * f x) * ((scalarStepWeight c x : ℝ) : ℂ) := by ring
      _ = (((‖f x‖ ^ 2 * scalarStepWeight c x : ℝ)) : ℂ) := by
          rw [hconj_f]; push_cast; rfl
  have hψ_zero : fourierCoeff ψ 0 = ((γ : ℝ) : ℂ) := by
    have h1 : ⟪Ms oneLp, Ms fLp⟫ = ⟪Ms fLp, Ms fLp⟫ := by
      have hsub : Ms oneLp = Ms fLp + Ms hLp := by simp [fLp, map_sub]
      rw [hsub, inner_add_left, horth hLp hh_pos, add_zero]
    rw [hMs_f_inner, hinner_Ms oneLp] at h1
    rw [← h1]
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with x hx
    rw [hx, star_one, one_mul]
  -- Helson–Lowdenslager: `star (f x) * ψ x = γ` a.e. on `Circle1`!
  have hHL_ae : (fun x : Circle1 => (((‖f x‖ ^ 2 * scalarStepWeight c x : ℝ)) : ℂ)) =ᵐ[haar1]
      fun _ => ((γ : ℝ) : ℂ) := by
    let G : Circle1 → ℂ := fun x => star (f x) * ψ x
    have hG_eq : G = fun x => (((‖f x‖ ^ 2 * scalarStepWeight c x : ℝ)) : ℂ) := by
      ext x
      simp only [G, ψ]
      have hconj_f : star (f x) * f x = (((‖f x‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (f x) * (((scalarStepWeight c x : ℝ) : ℂ) * f x)
          = (star (f x) * f x) * ((scalarStepWeight c x : ℝ) : ℂ) := by ring
        _ = (((‖f x‖ ^ 2 * scalarStepWeight c x : ℝ)) : ℂ) := by
            rw [hconj_f]; push_cast; rfl
    have hG_int : Integrable G haar1 := by
      have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (Ms fLp) (Ms fLp)
      refine h.congr ?_
      filter_upwards [mulL2_coeFn s hs_meas Bs hBs0 hs_bdd fLp] with x hxf
      rw [hxf]
      have hsq : ((Real.sqrt (scalarStepWeight c x) : ℝ) : ℂ) *
          ((Real.sqrt (scalarStepWeight c x) : ℝ) : ℂ) =
          ((scalarStepWeight c x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (scalarStepWeight_pos hc x))]
      simp only [G, ψ, s, RCLike.inner_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
      linear_combination (starRingEnd ℂ) (f x) * f x * hsq
    have hG_pos_four : ∀ m : ℤ, 0 < m → fourierCoeff G m = 0 := by
      intro m hm
      have hfm_bdd : ∀ x : Circle1, ‖fourier m x‖ ≤ 1 := fun x => by
        rw [fourier_apply, Circle.norm_coe]
      let Mfm := mulL2 (fourier m) (fourier m).continuous.aestronglyMeasurable 1 zero_le_one hfm_bdd
      let gm : Lp ℂ 2 haar1 := Mfm fLp
      have hgm_pos : gm ∈ posFreqSubmodule1 := by
        rw [mem_posFreqSubmodule1_iff]
        intro n hn
        rw [congrFun (fourierCoeff_congr_ae
          (mulL2_coeFn (fourier m) (fourier m).continuous.aestronglyMeasurable
            1 zero_le_one hfm_bdd fLp)) n]
        have hshift : fourierCoeff (fun x => fourier m x * f x) n = fourierCoeff f (n - m) := by
          simp only [fourierCoeff, smul_eq_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← mul_assoc, ← fourier_add]
          have : -n + m = -(n - m) := by ring
          rw [this]
        rw [hshift]
        exact hf_neg (n - m) (by omega)
      have h0 := horth gm hgm_pos
      rw [hinner_Ms gm] at h0
      rw [← h0]
      simp only [fourierCoeff, G, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [mulL2_coeFn (fourier m) (fourier m).continuous.aestronglyMeasurable
        1 zero_le_one hfm_bdd fLp] with x hxg
      rw [hxg]
      simp only [star_mul', RCLike.star_def, ← fourier_neg]
      ring
    have hG_all_four : ∀ m : ℤ, m ≠ 0 → fourierCoeff G m = 0 := by
      intro m hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hG_real : (fun x : Circle1 => star (G x)) = G := by
          ext x; rw [hG_eq]; simp
        have hst := fourierCoeff_star G m
        rw [hG_real, hG_pos_four (-m) (by omega), star_zero] at hst
        exact hst
      · exact hG_pos_four m hgt
    have hG_zero : fourierCoeff G 0 = ((γ : ℝ) : ℂ) := by
      simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
      rw [← hMs_f_inner, hinner_Ms fLp]
    rw [← hG_eq, ← hG_zero]
    exact ae_eq_const_of_fourierCoeff_ne_zero hG_int hG_all_four
  have hHL_real : ∀ᵐ x ∂haar1, ‖f x‖ ^ 2 * scalarStepWeight c x = γ := by
    filter_upwards [hHL_ae] with x hx
    exact Complex.ofReal_injective hx
  -- Prove `γ > 0`: if `γ ≤ 0`, then `f = 0` a.e., contradicting `fourierCoeff f 0 = 1`!
  have hγ_nn : 0 ≤ γ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (le_of_lt (scalarStepWeight_pos hc x))
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ_nn with h0 | hpos
    · exfalso
      have hf_ae0 : f =ᵐ[haar1] 0 := by
        filter_upwards [hHL_real] with x hx
        rw [← h0] at hx
        have hw_ne : scalarStepWeight c x ≠ 0 := ne_of_gt (scalarStepWeight_pos hc x)
        have hsq0 : ‖f x‖ ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_right hw_ne
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hc0 := congrFun (fourierCoeff_congr_ae hf_ae0) 0
      rw [hf_zero] at hc0
      have hzero0 : fourierCoeff (0 : Circle1 → ℂ) 0 = 0 := by
        simp [fourierCoeff]
      rw [hzero0] at hc0
      exact one_ne_zero hc0
    · exact hpos
  -- Pointwise essential bound on `f` and `ψ`!
  have hf_bdd_ae : ∀ᵐ x ∂haar1, ‖f x‖ ≤ Real.sqrt (γ / min c 1) := by
    filter_upwards [hHL_real] with x hx
    have hmin_pos : 0 < min c 1 := lt_min hc zero_lt_one
    have hle : ‖f x‖ ^ 2 * min c 1 ≤ γ := by
      rw [← hx]
      exact mul_le_mul_of_nonneg_left (scalarStepWeight_bounds c x).1 (sq_nonneg _)
    have hsq_le : ‖f x‖ ^ 2 ≤ γ / min c 1 := (le_div_iff₀ hmin_pos).mpr hle
    rw [← Real.sqrt_sq (norm_nonneg (f x))]
    exact Real.sqrt_le_sqrt hsq_le
  have hf_analytic : IsBoundedAnalytic f :=
    ⟨hf_memLp.aestronglyMeasurable,
      ⟨Real.sqrt (γ / min c 1), Real.sqrt_nonneg _, hf_bdd_ae⟩, hf_neg⟩
  -- 6-line half-period shift trial function `q(x) = γ⁻¹ * star (ψ (x + 1/2))`!
  let τ : Circle1 := (((1 / 2 : ℝ)) : Circle1)
  let q : Circle1 → ℂ := fun x => (((γ⁻¹ : ℝ)) : ℂ) * star (ψ (x + τ))
  have hmp_τ : MeasurePreserving (fun x : Circle1 => x + τ) haar1 haar1 :=
    measurePreserving_add_right haar1 τ
  have hq_meas : AEStronglyMeasurable q haar1 := by
    refine aestronglyMeasurable_const.mul
      (continuous_star.comp_aestronglyMeasurable ?_)
    exact hψ_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_τ.quasiMeasurePreserving
  have hq_norm_sq : ∀ᵐ x ∂haar1,
      ‖q x‖ ^ 2 * scalarStepWeight c x = γ⁻¹ * c := by
    let S_good : Set Circle1 := {y : Circle1 | ‖f y‖ ^ 2 * scalarStepWeight c y = γ}
    have hS_ae : S_good ∈ MeasureTheory.ae haar1 := hHL_real
    have hHL_shift : ∀ᵐ x ∂haar1, ‖f (x + τ)‖ ^ 2 * scalarStepWeight c (x + τ) = γ :=
      hmp_τ.quasiMeasurePreserving.tendsto_ae hS_ae
    filter_upwards [hHL_shift] with x hx
    simp only [q, ψ, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    have hγi_nn : 0 ≤ γ⁻¹ := inv_nonneg.mpr (le_of_lt hγ_pos)
    have hwτ_nn : 0 ≤ scalarStepWeight c (x + τ) := le_of_lt (scalarStepWeight_pos hc (x + τ))
    rw [abs_of_nonneg hγi_nn, abs_of_nonneg hwτ_nn]
    calc (γ⁻¹ * (scalarStepWeight c (x + τ) * ‖f (x + τ)‖)) ^ 2 * scalarStepWeight c x
        = γ⁻¹ ^ 2 * (‖f (x + τ)‖ ^ 2 * scalarStepWeight c (x + τ)) *
            (scalarStepWeight c (x + τ) * scalarStepWeight c x) := by ring
      _ = γ⁻¹ ^ 2 * γ * c := by rw [hx, scalarStepWeight_shift_half c x]
      _ = γ⁻¹ * c := by
          have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
          field_simp [hγ_ne]
  have hq_bdd : ∀ᵐ x ∂haar1, ‖q x‖ ≤ Real.sqrt (γ⁻¹ * c / min c 1) := by
    filter_upwards [hq_norm_sq] with x hx
    have hmin_pos : 0 < min c 1 := lt_min hc zero_lt_one
    have hle : ‖q x‖ ^ 2 * min c 1 ≤ γ⁻¹ * c := by
      rw [← hx]
      exact mul_le_mul_of_nonneg_left (scalarStepWeight_bounds c x).1 (sq_nonneg _)
    have hsq_le : ‖q x‖ ^ 2 ≤ γ⁻¹ * c / min c 1 := (le_div_iff₀ hmin_pos).mpr hle
    rw [← Real.sqrt_sq (norm_nonneg (q x))]
    exact Real.sqrt_le_sqrt hsq_le
  have hq_four : ∀ m : ℤ,
      fourierCoeff q m = (((γ⁻¹ : ℝ)) : ℂ) * fourier m τ * star (fourierCoeff ψ (-m)) := by
    intro m
    simp only [fourierCoeff, q, smul_eq_mul]
    change ∫ x : Circle1, fourier (-m) x * ((((γ⁻¹ : ℝ)) : ℂ) * star (ψ (x + τ))) ∂haar1 =
      (((γ⁻¹ : ℝ)) : ℂ) * fourier m τ * star (∫ y : Circle1, fourier (- -m) y * ψ y ∂haar1)
    have hsub : ∀ y : Circle1,
        fourier (-m) (y - τ) * ((((γ⁻¹ : ℝ)) : ℂ) * star (ψ y)) =
        (((γ⁻¹ : ℝ)) : ℂ) * fourier m τ * star (fourier m y * ψ y) := by
      intro y
      have hfm : fourier (-m) (y - τ) = fourier m τ * star (fourier m y) := by
        rw [sub_eq_add_neg, fourier_map_add (-m) y (-τ)]
        have h1 : fourier (-m) (-τ) = fourier m τ := by
          simp only [fourier_apply, neg_smul, smul_neg, neg_neg]
        rw [h1, fourier_neg, RCLike.star_def, mul_comm]
      rw [hfm, star_mul']
      simp only [RCLike.star_def, ψ, map_mul]
      ring
    have htr := integral_add_right_eq_self (μ := haar1)
      (fun y : Circle1 => fourier (-m) (y - τ) * ((((γ⁻¹ : ℝ)) : ℂ) * star (ψ y))) τ
    simp only [add_sub_cancel_right] at htr
    rw [htr]
    simp_rw [hsub]
    rw [integral_const_mul]
    have hconj : ∫ y : Circle1, star (fourier m y * ψ y) ∂haar1 =
        star (∫ y : Circle1, fourier m y * ψ y ∂haar1) := by
      simpa [RCLike.star_def] using
        (integral_conj (μ := haar1) (f := fun y => fourier m y * ψ y))
    rw [hconj, neg_neg]
  have hq_zero : fourierCoeff q 0 = 1 := by
    rw [hq_four 0, neg_zero, fourier_zero, mul_one, hψ_zero, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hγ_pos),
      Complex.ofReal_one]
  have hq_neg : ∀ m : ℤ, m < 0 → fourierCoeff q m = 0 := by
    intro m hm
    rw [hq_four m, hψ_co (-m) (by omega), star_zero, mul_zero]
  have hq_memLp : MemLp q 2 haar1 :=
    MemLp.of_bound hq_meas (Real.sqrt (γ⁻¹ * c / min c 1)) hq_bdd
  -- Pythagorean optimality: `q - f ∈ posFreqSubmodule1`, so `γ = ‖Ms f‖² ≤ ‖Ms q‖² = γ⁻¹ * c`!
  let qLp : Lp ℂ 2 haar1 := hq_memLp.toLp q
  let δLp : Lp ℂ 2 haar1 := qLp - fLp
  have hδ_pos : δLp ∈ posFreqSubmodule1 := by
    rw [mem_posFreqSubmodule1_iff]
    intro m hm
    have hcoe : (δLp : Circle1 → ℂ) =ᵐ[haar1] fun x => q x - f x := by
      filter_upwards [Lp.coeFn_sub qLp fLp, hq_memLp.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    rw [congrFun (fourierCoeff_congr_ae hcoe) m]
    have hsub : (fun x : Circle1 => q x - f x) = q + (-f) := by
      ext x; simp [sub_eq_add_neg]
    rw [hsub, congrFun (fourierCoeff.add (hq_memLp.integrable one_le_two) hf_int.neg) m,
      Pi.add_apply]
    have hneg_f : fourierCoeff (-f) m = -fourierCoeff f m := by
      have : (-f) = fun x => (-1 : ℂ) * f x := by ext x; simp
      rw [this, fourierCoeff.const_mul]; ring
    rw [hneg_f]
    by_cases hm0 : m = 0
    · subst hm0; rw [hq_zero, hf_zero, add_neg_cancel]
    · rw [hq_neg m (by omega), hf_neg m (by omega)]; simp
  have hpyth : ‖Ms fLp‖ ^ 2 ≤ ‖Ms qLp‖ ^ 2 := by
    have hsplit : Ms qLp = Ms fLp + Ms δLp := by
      simp [δLp, map_sub]
    have h0 : ⟪Ms fLp, Ms δLp⟫ = 0 := by
      rw [← inner_eq_zero_symm]
      exact horth δLp hδ_pos
    have hmul := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Ms fLp) (Ms δLp) h0
    rw [hsplit]
    nlinarith [hmul]
  have hMs_f_sq : ‖Ms fLp‖ ^ 2 = γ := by
    have h1 : (⟪Ms fLp, Ms fLp⟫).re = ‖Ms fLp‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h1, hMs_f_inner, Complex.ofReal_re]
  have hMs_q_sq : ‖Ms qLp‖ ^ 2 = γ⁻¹ * c := by
    rw [l2_norm_sq_eq_integral (Ms qLp)]
    have hae : (fun x : Circle1 => ‖(Ms qLp : Circle1 → ℂ) x‖ ^ 2) =ᵐ[haar1]
        fun _ => γ⁻¹ * c := by
      filter_upwards [mulL2_coeFn s hs_meas Bs hBs0 hs_bdd qLp,
        hq_memLp.coeFn_toLp, hq_norm_sq] with x hx1 hx2 hx3
      rw [hx1, hx2, norm_mul, mul_pow]
      simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (scalarStepWeight_pos hc x))]
      rw [mul_comm, hx3]
    rw [integral_congr_ae hae, integral_const]
    simp
  rw [hMs_f_sq, hMs_q_sq] at hpyth
  have hγ_sq : γ ^ 2 ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left hpyth (le_of_lt hγ_pos)
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
    have hrhs : γ * (γ⁻¹ * c) = c := by field_simp [hγ_ne]
    rw [hrhs] at hmul
    nlinarith
  have hγ_le : γ ≤ Real.sqrt c := by
    rw [← Real.sqrt_sq (le_of_lt hγ_pos)]
    exact Real.sqrt_le_sqrt hγ_sq
  exact ⟨f, hf_analytic, hf_zero, hγ_le⟩

/-! ## 3. Oriented `2 × 2` Circle Matrix Harmonic Mean & Tensor Square-Root Domination -/

/-- `n`-fold alternative sum `Γ_n = P_alt^{⊗ n} + Q_alt^{⊗ n}` on `(ℂ²)^{⊗ n}`. -/
def altSum (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  matTensorPow P_alt n + matTensorPow Q_alt n

lemma isPD_altSum (n : ℕ) : IsPD (altSum n) :=
  (isPD_matTensorPow isPD_P_alt n).add_isPSD (isPSD_matTensorPow isPD_Q_alt.isPSD n)

/-- First quarter-circle indicator `χ_{[0, 1/4)}` on `Circle1`. -/
def chiQuarter1 : Circle1 → ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t => if t < (1 / 4 : ℝ) then 1 else 0)

/-- Second quarter-circle indicator `χ_{[1/4, 1/2)}` on `Circle1`. -/
def chiQuarter2 : Circle1 → ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t => if (1 / 4 : ℝ) ≤ t ∧ t < (1 / 2 : ℝ) then 1 else 0)

lemma measurable_chiQuarter1 : Measurable chiQuarter1 :=
  measurable_liftIco1 (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma measurable_chiQuarter2 : Measurable chiQuarter2 :=
  measurable_liftIco1
    (Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const measurable_const)

/-- Oriented Pauli step matrix `W(x) = Z χ_{[0,1/4)}(x) + X χ_{[1/4,1/2)}(x)` on `Circle1`. -/
def circleW (x : Circle1) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((chiQuarter1 x : ℝ) : ℂ) • pauliZ + ((chiQuarter2 x : ℝ) : ℂ) • pauliX

/-- Scaled positive-definite circle weight `W̃(x) = I_2 + (1/20) W(x)`. -/
def circleTildeW (x : Circle1) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 20 : ℂ)) • circleW x

lemma tildeW_three_branches (x : Circle1) :
    ∃ t ∈ Set.Ico (0 : ℝ) (0 + 1), (t : Circle1) = x ∧
      circleTildeW x = if t < (1 / 4 : ℝ) then ((2 : ℂ)) • P_alt
        else if t < (1 / 2 : ℝ) then ((2 : ℂ)) • Q_alt
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  refine ⟨t, ht', rfl, ?_⟩
  unfold circleTildeW circleW chiQuarter1 chiQuarter2
  rw [AddCircle.liftIco_coe_apply ht', AddCircle.liftIco_coe_apply ht']
  by_cases h1 : t < (1 / 4 : ℝ)
  · have hnot2 : ¬ ((1 / 4 : ℝ) ≤ t ∧ t < (1 / 2 : ℝ)) := fun h => not_lt_of_ge h.1 h1
    simp only [h1, hnot2, ↓reduceIte]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_alt, pauliZ, mat2] <;> norm_num
  · by_cases h2 : t < (1 / 2 : ℝ)
    · have hge : (1 / 4 : ℝ) ≤ t := not_lt.mp h1
      have hand : (1 / 4 : ℝ) ≤ t ∧ t < (1 / 2 : ℝ) := ⟨hge, h2⟩
      simp only [h1, hand, ↓reduceIte]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q_alt, pauliX, mat2]
    · simp only [h1, h2, and_false, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero,
        smul_zero]

lemma isPD_two_smul_P_alt : IsPD (((2 : ℂ)) • P_alt) := by
  have : ((2 : ℂ)) • P_alt = (((2 : ℝ)) : ℂ) • P_alt := by norm_num
  rw [this]
  refine ⟨isHermitian_real_smul 2 isPD_P_alt.1, ?_⟩
  intro v hv
  have h := isPD_P_alt.2 v hv
  have hq : vecQuad ((((2 : ℝ)) : ℂ) • P_alt) v = ((2 : ℂ)) * vecQuad P_alt v := by
    simp [vecQuad, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hq]
  have him : (vecQuad P_alt v).im = 0 := vecQuad_im_zero_of_hermitian isPD_P_alt.1 v
  simp [Complex.mul_re, him]
  linarith

lemma isPD_two_smul_Q_alt : IsPD (((2 : ℂ)) • Q_alt) := by
  have : ((2 : ℂ)) • Q_alt = (((2 : ℝ)) : ℂ) • Q_alt := by norm_num
  rw [this]
  refine ⟨isHermitian_real_smul 2 isPD_Q_alt.1, ?_⟩
  intro v hv
  have h := isPD_Q_alt.2 v hv
  have hq : vecQuad ((((2 : ℝ)) : ℂ) • Q_alt) v = ((2 : ℂ)) * vecQuad Q_alt v := by
    simp [vecQuad, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hq]
  have him : (vecQuad Q_alt v).im = 0 := vecQuad_im_zero_of_hermitian isPD_Q_alt.1 v
  simp [Complex.mul_re, him]
  linarith

/-- Pointwise Hermitian positive square root `S(x) = W̃(x)^{1/2}` (3-branch piecewise constant!). -/
def tildeWSqrt : Circle1 → Matrix (Fin 2) (Fin 2) ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t =>
    if t < (1 / 4 : ℝ) then matPow isPD_two_smul_P_alt.1 (1 / 2)
    else if t < (1 / 2 : ℝ) then matPow isPD_two_smul_Q_alt.1 (1 / 2)
    else (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Pointwise inverse square root `S(x)⁻¹ = W̃(x)^{-1/2}` (3-branch piecewise constant!). -/
def tildeWSqrtInv : Circle1 → Matrix (Fin 2) (Fin 2) ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun t =>
    if t < (1 / 4 : ℝ) then matPow isPD_two_smul_P_alt.1 (-(1 / 2))
    else if t < (1 / 2 : ℝ) then matPow isPD_two_smul_Q_alt.1 (-(1 / 2))
    else (1 : Matrix (Fin 2) (Fin 2) ℂ))

lemma tildeWSqrt_props (x : Circle1) :
    (tildeWSqrt x).IsHermitian ∧
    tildeWSqrt x * tildeWSqrt x = circleTildeW x ∧
    tildeWSqrtInv x * tildeWSqrt x = 1 ∧
    tildeWSqrt x * tildeWSqrtInv x = 1 := by
  obtain ⟨t, ht', htx, hW⟩ := tildeW_three_branches x
  subst htx
  unfold tildeWSqrt tildeWSqrtInv
  rw [AddCircle.liftIco_coe_apply ht', AddCircle.liftIco_coe_apply ht', hW]
  by_cases h1 : t < 1 / 4
  · simp only [h1, ↓reduceIte]
    exact ⟨isHermitian_matPow _ _, matPow_half_sq isPD_two_smul_P_alt,
      matPow_neg_mul_self isPD_two_smul_P_alt (1 / 2),
      self_mul_matPow_neg isPD_two_smul_P_alt (1 / 2)⟩
  · by_cases h2 : t < 1 / 2
    · simp only [h1, ↓reduceIte, h2]
      exact ⟨isHermitian_matPow _ _, matPow_half_sq isPD_two_smul_Q_alt,
        matPow_neg_mul_self isPD_two_smul_Q_alt (1 / 2),
        self_mul_matPow_neg isPD_two_smul_Q_alt (1 / 2)⟩
    · simp only [h1, ↓reduceIte, h2, isHermitian_one, Matrix.mul_one, and_self]

lemma tildeW_isHermitian (x : Circle1) : (circleTildeW x).IsHermitian := by
  have ⟨hH, hsq, _, _⟩ := tildeWSqrt_props x
  rw [← hsq]
  rw [Matrix.IsHermitian, conjTranspose_mul, hH.eq]

/-- Pointwise quadratic lower bound `v^* W̃(x) v ≥ (19/20) ‖v‖²` for ALL `x : Circle1` and `v ∈ ℂ²`! -/
lemma tildeW_quad_ge (x : Circle1) (v : Fin 2 → ℂ) :
    (19 / 20 : ℝ) * (∑ i : Fin 2, ‖v i‖ ^ 2) ≤ (vecQuad (circleTildeW x) v).re := by
  obtain ⟨t, _, _, hW⟩ := tildeW_three_branches x
  rw [hW]
  have hnorm_re : ∀ a : ℂ, (star a * a).re = ‖a‖ ^ 2 := fun a => by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  by_cases h1 : t < (1 / 4 : ℝ)
  · simp only [h1, ↓reduceIte]
    simp only [vecQuad, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      P_alt, pauliZ, mat2, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      h10_ne, h01_ne, ↓reduceIte]
    have h0 := hnorm_re (v 0)
    have h1' := hnorm_re (v 1)
    have hrew : ((2 : ℂ) * ((1 / 2 : ℂ) * (1 + (1 / 20 : ℂ) * 1)) * v 0 +
          (2 : ℂ) * ((1 / 2 : ℂ) * (0 + (1 / 20 : ℂ) * 0)) * v 1) = (21 / 20 : ℂ) * v 0 ∧
        ((2 : ℂ) * ((1 / 2 : ℂ) * (0 + (1 / 20 : ℂ) * 0)) * v 0 +
          (2 : ℂ) * ((1 / 2 : ℂ) * (1 + (1 / 20 : ℂ) * (-1))) * v 1) = (19 / 20 : ℂ) * v 1 := by
      constructor <;> ring
    rw [hrew.1, hrew.2]
    have hre_eq : (star (v 0) * ((21 / 20 : ℂ) * v 0) + star (v 1) * ((19 / 20 : ℂ) * v 1)).re =
        (21 / 20 : ℝ) * (star (v 0) * v 0).re + (19 / 20 : ℝ) * (star (v 1) * v 1).re := by
      have e1 : star (v 0) * ((21 / 20 : ℂ) * v 0) = (((21 / 20 : ℝ)) : ℂ) * (star (v 0) * v 0) := by
        push_cast; ring
      have e2 : star (v 1) * ((19 / 20 : ℂ) * v 1) = (((19 / 20 : ℝ)) : ℂ) * (star (v 1) * v 1) := by
        push_cast; ring
      rw [e1, e2, Complex.add_re, Complex.mul_re, Complex.mul_re]
      simp
    rw [hre_eq, h0, h1']
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  · by_cases h2 : t < (1 / 2 : ℝ)
    · simp only [h1, h2, ↓reduceIte]
      simp only [vecQuad, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Q_alt, pauliX, mat2, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        h10_ne, h01_ne, ↓reduceIte]
      have h0 := hnorm_re (v 0)
      have h1' := hnorm_re (v 1)
      have hrew : ((2 : ℂ) * ((1 / 2 : ℂ) * (1 + (1 / 20 : ℂ) * 0)) * v 0 +
            (2 : ℂ) * ((1 / 2 : ℂ) * (0 + (1 / 20 : ℂ) * 1)) * v 1) =
            v 0 + (1 / 20 : ℂ) * v 1 ∧
          ((2 : ℂ) * ((1 / 2 : ℂ) * (0 + (1 / 20 : ℂ) * 1)) * v 0 +
            (2 : ℂ) * ((1 / 2 : ℂ) * (1 + (1 / 20 : ℂ) * 0)) * v 1) =
            (1 / 20 : ℂ) * v 0 + v 1 := by
        constructor <;> ring
      rw [hrew.1, hrew.2]
      have hcross : -(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ 2 * (star (v 0) * v 1).re := by
        have hdiff : 0 ≤ ‖v 0 + v 1‖ ^ 2 := sq_nonneg _
        have hexp : ‖v 0 + v 1‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + 2 * (star (v 0) * v 1).re := by
          have hc : star (v 0 + v 1) * (v 0 + v 1) = (((‖v 0 + v 1‖ ^ 2 : ℝ)) : ℂ) := by
            rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hre := congrArg Complex.re hc
          simp only [Complex.ofReal_re, star_add, mul_add, add_mul, Complex.add_re] at hre
          have hsym : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
            have : star (v 1) * v 0 = star (star (v 0) * v 1) := by simp [mul_comm]
            rw [this, RCLike.star_def, Complex.conj_re]
          rw [h0, h1', hsym] at hre
          linarith
        linarith
      have hre_eq : (star (v 0) * (v 0 + (1 / 20 : ℂ) * v 1) +
            star (v 1) * ((1 / 20 : ℂ) * v 0 + v 1)).re =
          ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + (1 / 10 : ℝ) * (star (v 0) * v 1).re := by
        have hsym : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
          have : star (v 1) * v 0 = star (star (v 0) * v 1) := by simp [mul_comm]
          rw [this, RCLike.star_def, Complex.conj_re]
        have e1 : star (v 0) * (v 0 + (1 / 20 : ℂ) * v 1) +
            star (v 1) * ((1 / 20 : ℂ) * v 0 + v 1) =
            star (v 0) * v 0 + star (v 1) * v 1 +
            (((1 / 20 : ℝ)) : ℂ) * (star (v 0) * v 1 + star (v 1) * v 0) := by
          push_cast; ring
        rw [e1, Complex.add_re, Complex.add_re, h0, h1', Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, hsym, zero_mul, sub_zero]
        ring
      rw [hre_eq]
      linarith
    · simp only [h1, h2, ↓reduceIte]
      simp only [vecQuad, one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Complex.add_re, hnorm_re]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

/-- Two-component Hilbert space `ℋ₂ = L²(Circle1, ℂ²)` via `PiLp 2`. -/
abbrev H2Circle : Type := PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 haar1)

/-- Strictly positive-frequency vector subspace `𝒜_+ ⊂ ℋ₂`. -/
def posFreqSubmodule2 : Submodule ℂ H2Circle where
  carrier := {g | ∀ i : Fin 2, g i ∈ posFreqSubmodule1}
  add_mem' := fun {_a _b} ha hb i => posFreqSubmodule1.add_mem (ha i) (hb i)
  zero_mem' := fun _ => posFreqSubmodule1.zero_mem
  smul_mem' := fun c {_a} ha i => posFreqSubmodule1.smul_mem c (ha i)

lemma isClosed_posFreqSubmodule2 : IsClosed (posFreqSubmodule2 : Set H2Circle) := by
  have heq : (posFreqSubmodule2 : Set H2Circle) =
      ⋂ i : Fin 2, {g : H2Circle | g i ∈ (posFreqSubmodule1 : Set (Lp ℂ 2 haar1))} := by
    ext g; simp [posFreqSubmodule2]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_posFreqSubmodule1.preimage (PiLp.continuous_apply 2 _ i)

/-- Pointwise `2 × 2` bounded measurable matrix multiplication on `H2Circle`. -/
def matMulH2 (A : Circle1 → Matrix (Fin 2) (Fin 2) ℂ)
    (hA_meas : ∀ i j : Fin 2, AEStronglyMeasurable (fun x => A x i j) haar1)
    (B : ℝ) (hB0 : 0 ≤ B) (hA_bdd : ∀ x : Circle1, ∀ i j : Fin 2, ‖A x i j‖ ≤ B) :
    H2Circle →L[ℂ] H2Circle :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => Lp ℂ 2 haar1)
  e.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      ∑ j : Fin 2,
        (mulL2 (fun x => A x i j) (hA_meas i j) B hB0 (fun x => hA_bdd x i j)) ∘L
          (ContinuousLinearMap.proj j)) ∘L
    e.toContinuousLinearMap

lemma matMulH2_apply_coeFn (A : Circle1 → Matrix (Fin 2) (Fin 2) ℂ)
    (hA_meas : ∀ i j : Fin 2, AEStronglyMeasurable (fun x => A x i j) haar1)
    (B : ℝ) (hB0 : 0 ≤ B) (hA_bdd : ∀ x : Circle1, ∀ i j : Fin 2, ‖A x i j‖ ≤ B)
    (g : H2Circle) (i : Fin 2) :
    ((matMulH2 A hA_meas B hB0 hA_bdd g) i : Circle1 → ℂ) =ᵐ[haar1]
      fun x => ∑ j : Fin 2, A x i j * (g j : Circle1 → ℂ) x := by
  have happ : (matMulH2 A hA_meas B hB0 hA_bdd g) i =
      mulL2 (fun x => A x i 0) (hA_meas i 0) B hB0 (fun x => hA_bdd x i 0) (g 0) +
      mulL2 (fun x => A x i 1) (hA_meas i 1) B hB0 (fun x => hA_bdd x i 1) (g 1) := by
    simp [matMulH2, Fin.sum_univ_two]
  rw [happ]
  filter_upwards [Lp.coeFn_add
      (mulL2 (fun x => A x i 0) (hA_meas i 0) B hB0 (fun x => hA_bdd x i 0) (g 0))
      (mulL2 (fun x => A x i 1) (hA_meas i 1) B hB0 (fun x => hA_bdd x i 1) (g 1)),
    mulL2_coeFn (fun x => A x i 0) (hA_meas i 0) B hB0 (fun x => hA_bdd x i 0) (g 0),
    mulL2_coeFn (fun x => A x i 1) (hA_meas i 1) B hB0 (fun x => hA_bdd x i 1) (g 1)]
    with x hxadd hx0 hx1
  rw [hxadd, Pi.add_apply, hx0, hx1, Fin.sum_univ_two]

def B_tildeWSqrt : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (‖matPow isPD_two_smul_P_alt.1 (1 / 2) i j‖ +
     ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) i j‖ + 1)

def B_tildeWSqrtInv : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j‖ +
     ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j‖ + 1)

lemma tildeWSqrt_entry_meas (i j : Fin 2) :
    AEStronglyMeasurable (fun x => tildeWSqrt x i j) haar1 := by
  have heq : (fun x : Circle1 => tildeWSqrt x i j) =
      AddCircle.liftIco (1 : ℝ) 0 (fun t =>
        if t < (1 / 4 : ℝ) then matPow isPD_two_smul_P_alt.1 (1 / 2) i j
        else if t < (1 / 2 : ℝ) then matPow isPD_two_smul_Q_alt.1 (1 / 2) i j
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    ext x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    unfold tildeWSqrt
    rw [AddCircle.liftIco_coe_apply ht', AddCircle.liftIco_coe_apply ht']
    split_ifs <;> rfl
  rw [heq]
  exact (measurable_liftIco1
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable

lemma tildeWSqrtInv_entry_meas (i j : Fin 2) :
    AEStronglyMeasurable (fun x => tildeWSqrtInv x i j) haar1 := by
  have heq : (fun x : Circle1 => tildeWSqrtInv x i j) =
      AddCircle.liftIco (1 : ℝ) 0 (fun t =>
        if t < (1 / 4 : ℝ) then matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j
        else if t < (1 / 2 : ℝ) then matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    ext x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    unfold tildeWSqrtInv
    rw [AddCircle.liftIco_coe_apply ht', AddCircle.liftIco_coe_apply ht']
    split_ifs <;> rfl
  rw [heq]
  exact (measurable_liftIco1
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable

lemma B_tildeWSqrt_nonneg : 0 ≤ B_tildeWSqrt :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma B_tildeWSqrtInv_nonneg : 0 ≤ B_tildeWSqrtInv :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma tildeWSqrt_entry_bdd (x : Circle1) (i j : Fin 2) :
    ‖tildeWSqrt x i j‖ ≤ B_tildeWSqrt := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  have hterm_le : ‖matPow isPD_two_smul_P_alt.1 (1 / 2) i j‖ +
      ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) i j‖ + 1 ≤ B_tildeWSqrt := by
    unfold B_tildeWSqrt
    have h1 : ‖matPow isPD_two_smul_P_alt.1 (1 / 2) i j‖ +
        ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) i j‖ + 1 ≤
        ∑ k : Fin 2, (‖matPow isPD_two_smul_P_alt.1 (1 / 2) i k‖ +
          ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) i k‖ + 1) :=
      Finset.single_le_sum
        (f := fun k : Fin 2 => ‖matPow isPD_two_smul_P_alt.1 (1 / 2) i k‖ +
          ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) i k‖ + 1)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    exact le_trans h1 (Finset.single_le_sum
      (f := fun l : Fin 2 => ∑ k : Fin 2, (‖matPow isPD_two_smul_P_alt.1 (1 / 2) l k‖ +
        ‖matPow isPD_two_smul_Q_alt.1 (1 / 2) l k‖ + 1))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
  unfold tildeWSqrt
  rw [AddCircle.liftIco_coe_apply ht']
  split_ifs
  · linarith [norm_nonneg (matPow isPD_two_smul_Q_alt.1 (1 / 2) i j)]
  · linarith [norm_nonneg (matPow isPD_two_smul_P_alt.1 (1 / 2) i j)]
  · have h1le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    linarith [norm_nonneg (matPow isPD_two_smul_P_alt.1 (1 / 2) i j),
      norm_nonneg (matPow isPD_two_smul_Q_alt.1 (1 / 2) i j)]

lemma tildeWSqrtInv_entry_bdd (x : Circle1) (i j : Fin 2) :
    ‖tildeWSqrtInv x i j‖ ≤ B_tildeWSqrtInv := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  have hterm_le : ‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j‖ +
      ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j‖ + 1 ≤ B_tildeWSqrtInv := by
    unfold B_tildeWSqrtInv
    have h1 : ‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j‖ +
        ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j‖ + 1 ≤
        ∑ k : Fin 2, (‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i k‖ +
          ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i k‖ + 1) :=
      Finset.single_le_sum
        (f := fun k : Fin 2 => ‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i k‖ +
          ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i k‖ + 1)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    exact le_trans h1 (Finset.single_le_sum
      (f := fun l : Fin 2 => ∑ k : Fin 2, (‖matPow isPD_two_smul_P_alt.1 (-(1 / 2)) l k‖ +
        ‖matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) l k‖ + 1))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
  unfold tildeWSqrtInv
  rw [AddCircle.liftIco_coe_apply ht']
  split_ifs
  · linarith [norm_nonneg (matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j)]
  · linarith [norm_nonneg (matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j)]
  · have h1le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    linarith [norm_nonneg (matPow isPD_two_smul_P_alt.1 (-(1 / 2)) i j),
      norm_nonneg (matPow isPD_two_smul_Q_alt.1 (-(1 / 2)) i j)]

/-- Multiplication by `S(x) = W̃(x)^{1/2}` on `H2Circle`. -/
def opMS : H2Circle →L[ℂ] H2Circle :=
  matMulH2 tildeWSqrt tildeWSqrt_entry_meas B_tildeWSqrt B_tildeWSqrt_nonneg tildeWSqrt_entry_bdd

/-- Multiplication by `S(x)⁻¹ = W̃(x)^{-1/2}` on `H2Circle`. -/
def opMSInv : H2Circle →L[ℂ] H2Circle :=
  matMulH2 tildeWSqrtInv tildeWSqrtInv_entry_meas B_tildeWSqrtInv B_tildeWSqrtInv_nonneg
    tildeWSqrtInv_entry_bdd

lemma opMS_apply_coeFn (g : H2Circle) (i : Fin 2) :
    ((opMS g).ofLp i : Circle1 → ℂ) =ᵐ[haar1]
      fun x => ∑ j : Fin 2, tildeWSqrt x i j * (g.ofLp j : Circle1 → ℂ) x :=
  matMulH2_apply_coeFn tildeWSqrt tildeWSqrt_entry_meas B_tildeWSqrt
    B_tildeWSqrt_nonneg tildeWSqrt_entry_bdd g i

lemma opMSInv_apply_coeFn (g : H2Circle) (i : Fin 2) :
    ((opMSInv g).ofLp i : Circle1 → ℂ) =ᵐ[haar1]
      fun x => ∑ j : Fin 2, tildeWSqrtInv x i j * (g.ofLp j : Circle1 → ℂ) x :=
  matMulH2_apply_coeFn tildeWSqrtInv tildeWSqrtInv_entry_meas B_tildeWSqrtInv
    B_tildeWSqrtInv_nonneg tildeWSqrtInv_entry_bdd g i

lemma opMSInv_opMS (g : H2Circle) : opMSInv (opMS g) = g := by
  refine PiLp.ext fun i => ?_
  rw [Lp.ext_iff]
  filter_upwards [opMSInv_apply_coeFn (opMS g) i,
    opMS_apply_coeFn g 0, opMS_apply_coeFn g 1] with x hx h0 h1
  rw [hx, Fin.sum_univ_two, h0, h1, Fin.sum_univ_two, Fin.sum_univ_two]
  have hinv := (tildeWSqrt_props x).2.2.1
  have hi0 := congrFun (congrFun hinv i) 0
  have hi1 := congrFun (congrFun hinv i) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hi0 hi1
  calc tildeWSqrtInv x i 0 * (tildeWSqrt x 0 0 * (g 0 : Circle1 → ℂ) x +
          tildeWSqrt x 0 1 * (g 1 : Circle1 → ℂ) x) +
        tildeWSqrtInv x i 1 * (tildeWSqrt x 1 0 * (g 0 : Circle1 → ℂ) x +
          tildeWSqrt x 1 1 * (g 1 : Circle1 → ℂ) x)
      = (tildeWSqrtInv x i 0 * tildeWSqrt x 0 0 + tildeWSqrtInv x i 1 * tildeWSqrt x 1 0) *
          (g 0 : Circle1 → ℂ) x +
        (tildeWSqrtInv x i 0 * tildeWSqrt x 0 1 + tildeWSqrtInv x i 1 * tildeWSqrt x 1 1) *
          (g 1 : Circle1 → ℂ) x := by ring
    _ = ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * (g.ofLp j : Circle1 → ℂ) x := by
        rw [Fin.sum_univ_two, hi0, hi1]
    _ = (g.ofLp i : Circle1 → ℂ) x := by
        rw [Finset.sum_eq_single i
          (fun j _ hji => by rw [Matrix.one_apply_ne (Ne.symm hji), zero_mul])
          (fun hi => False.elim (hi (Finset.mem_univ i))),
          Matrix.one_apply_eq, one_mul]

lemma opMS_opMSInv (g : H2Circle) : opMS (opMSInv g) = g := by
  refine PiLp.ext fun i => ?_
  rw [Lp.ext_iff]
  filter_upwards [opMS_apply_coeFn (opMSInv g) i,
    opMSInv_apply_coeFn g 0, opMSInv_apply_coeFn g 1] with x hx h0 h1
  rw [hx, Fin.sum_univ_two, h0, h1, Fin.sum_univ_two, Fin.sum_univ_two]
  have hinv := (tildeWSqrt_props x).2.2.2
  have hi0 := congrFun (congrFun hinv i) 0
  have hi1 := congrFun (congrFun hinv i) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hi0 hi1
  calc tildeWSqrt x i 0 * (tildeWSqrtInv x 0 0 * (g 0 : Circle1 → ℂ) x +
          tildeWSqrtInv x 0 1 * (g 1 : Circle1 → ℂ) x) +
        tildeWSqrt x i 1 * (tildeWSqrtInv x 1 0 * (g 0 : Circle1 → ℂ) x +
          tildeWSqrtInv x 1 1 * (g 1 : Circle1 → ℂ) x)
      = (tildeWSqrt x i 0 * tildeWSqrtInv x 0 0 + tildeWSqrt x i 1 * tildeWSqrtInv x 1 0) *
          (g 0 : Circle1 → ℂ) x +
        (tildeWSqrt x i 0 * tildeWSqrtInv x 0 1 + tildeWSqrt x i 1 * tildeWSqrtInv x 1 1) *
          (g 1 : Circle1 → ℂ) x := by ring
    _ = ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * (g.ofLp j : Circle1 → ℂ) x := by
        rw [Fin.sum_univ_two, hi0, hi1]
    _ = (g.ofLp i : Circle1 → ℂ) x := by
        rw [Finset.sum_eq_single i
          (fun j _ hji => by rw [Matrix.one_apply_ne (Ne.symm hji), zero_mul])
          (fun hi => False.elim (hi (Finset.mem_univ i))),
          Matrix.one_apply_eq, one_mul]

/-- Closed image subspace `𝒦₂ = opMS(𝒜_+) = opMSInv⁻¹(𝒜_+) ⊂ H2Circle`. -/
def weightedPosFreqSubmodule2 : Submodule ℂ H2Circle :=
  posFreqSubmodule2.comap opMSInv.toLinearMap

lemma isClosed_weightedPosFreqSubmodule2 :
    IsClosed (weightedPosFreqSubmodule2 : Set H2Circle) :=
  isClosed_posFreqSubmodule2.preimage opMSInv.continuous

instance instCompleteSpaceWeightedPosFreq2 : CompleteSpace weightedPosFreqSubmodule2 :=
  isClosed_weightedPosFreqSubmodule2.completeSpace_coe

/-- Constant vector in `H2Circle` corresponding to `u : Fin 2 → ℂ`. -/
def constH2 (u : Fin 2 → ℂ) : H2Circle :=
  WithLp.toLp 2 (fun i : Fin 2 => (memLp_const (u i)).toLp (fun _ => u i))

lemma constH2_apply_coeFn (u : Fin 2 → ℂ) (i : Fin 2) :
    ((constH2 u).ofLp i : Circle1 → ℂ) =ᵐ[haar1] fun _ => u i :=
  (memLp_const (u i)).coeFn_toLp

/-- Optimal analytic `L²` columns `F_col k ∈ H2Circle` minimizing `‖opMS (e_k - h)‖²` over `h ∈ 𝒜_+`. -/
def circleFCol (k : Fin 2) : H2Circle :=
  let ek := constH2 (Pi.single k 1)
  ek - opMSInv (weightedPosFreqSubmodule2.starProjection (opMS ek))

/-- Oriented `2 × 2` circle matrix harmonic mean `circleH = ℋ(I + (1/20) W)`! -/
def circleH : Matrix (Fin 2) (Fin 2) ℂ :=
  fun j k => ⟪opMS (circleFCol j), opMS (circleFCol k)⟫

/-- Scaled oriented `2 × 2` circle certificate matrix `circleM = 2^{-1/2} circleH`! -/
def circleM : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 2 : ℝ)) : ℂ) • circleH

lemma inner_opMS_eq_integral_tildeW (a b : H2Circle) :
    ⟪opMS a, opMS b⟫ =
      ∫ x : Circle1,
        (∑ j : Fin 2, star ((a j : Circle1 → ℂ) x) *
          (∑ k : Fin 2, circleTildeW x j k * (b k : Circle1 → ℂ) x)) ∂haar1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  rw [← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [opMS_apply_coeFn a 0, opMS_apply_coeFn a 1,
    opMS_apply_coeFn b 0, opMS_apply_coeFn b 1] with x ha0 ha1 hb0 hb1
  rw [RCLike.inner_apply, RCLike.inner_apply, ha0, ha1, hb0, hb1]
  simp only [Fin.sum_univ_two, map_add, map_mul, RCLike.star_def]
  have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
  have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
    have hpq := congrFun (congrFun hSH.eq q) p
    simpa [conjTranspose_apply, RCLike.star_def] using hpq
  rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
  have hw00 := congrFun (congrFun hS2 0) 0
  have hw01 := congrFun (congrFun hS2 0) 1
  have hw10 := congrFun (congrFun hS2 1) 0
  have hw11 := congrFun (congrFun hS2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
  rw [← hw00, ← hw01, ← hw10, ← hw11]
  ring

lemma circleFCol_orth (k : Fin 2) (g : H2Circle) (hg : g ∈ posFreqSubmodule2) :
    ⟪opMS g, opMS (circleFCol k)⟫ = 0 := by
  let ek := constH2 (Pi.single k 1)
  have hMs_col : opMS (circleFCol k) =
      opMS ek - weightedPosFreqSubmodule2.starProjection (opMS ek) := by
    dsimp only [ek, circleFCol]
    rw [map_sub, opMS_opMSInv]
  have hgK : opMS g ∈ weightedPosFreqSubmodule2 := by
    change opMSInv (opMS g) ∈ posFreqSubmodule2
    rwa [opMSInv_opMS]
  rw [hMs_col, ← inner_eq_zero_symm]
  exact weightedPosFreqSubmodule2.starProjection_inner_eq_zero (opMS ek) (opMS g) hgK

/-- Exact quadratic variational representation of `u^* circleH u` for any `u ∈ ℂ²`:
    there exists `h_u ∈ 𝒜_+` such that `u^* circleH u = ‖opMS (constH2 u - h_u)‖²`! -/
lemma vecQuad_circleH_eq_norm_sq (u : Fin 2 → ℂ) :
    ∃ hu : H2Circle, hu ∈ posFreqSubmodule2 ∧
      vecQuad circleH u = (((‖opMS (constH2 u - hu)‖ ^ 2 : ℝ)) : ℂ) ∧
      (vecQuad circleH u).re = ‖opMS (constH2 u - hu)‖ ^ 2 := by
  let hcol : Fin 2 → H2Circle := fun k =>
    opMSInv (weightedPosFreqSubmodule2.starProjection (opMS (constH2 (Pi.single k 1))))
  have hhcol_mem : ∀ k : Fin 2, hcol k ∈ posFreqSubmodule2 := fun k =>
    weightedPosFreqSubmodule2.starProjection_apply_mem (opMS (constH2 (Pi.single k 1)))
  let hu : H2Circle := u 0 • hcol 0 + u 1 • hcol 1
  have hhu_mem : hu ∈ posFreqSubmodule2 :=
    posFreqSubmodule2.add_mem (posFreqSubmodule2.smul_mem (u 0) (hhcol_mem 0))
      (posFreqSubmodule2.smul_mem (u 1) (hhcol_mem 1))
  have hcomb : u 0 • circleFCol 0 + u 1 • circleFCol 1 = constH2 u - hu := by
    have hconst : u 0 • constH2 (Pi.single 0 1) + u 1 • constH2 (Pi.single 1 1) = constH2 u := by
      refine PiLp.ext fun i => ?_
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_add (u 0 • (constH2 (Pi.single 0 1)).ofLp i)
          (u 1 • (constH2 (Pi.single 1 1)).ofLp i),
        Lp.coeFn_smul (u 0) ((constH2 (Pi.single 0 1)).ofLp i),
        Lp.coeFn_smul (u 1) ((constH2 (Pi.single 1 1)).ofLp i),
        constH2_apply_coeFn (Pi.single (0 : Fin 2) (1 : ℂ)) i,
        constH2_apply_coeFn (Pi.single (1 : Fin 2) (1 : ℂ)) i,
        constH2_apply_coeFn u i] with x hadd hs0 hs1 hc0 hc1 hcu
      change (((u 0 • (constH2 (Pi.single 0 1)).ofLp i +
        u 1 • (constH2 (Pi.single 1 1)).ofLp i : Lp ℂ 2 haar1)) : Circle1 → ℂ) x =
        ((constH2 u).ofLp i : Circle1 → ℂ) x
      rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hc0, hc1, hcu,
        smul_eq_mul, smul_eq_mul]
      fin_cases i <;> simp
    simp only [circleFCol, hcol, hu, smul_sub]
    rw [← hconst]
    abel
  let w : H2Circle := opMS (constH2 u - hu)
  have hw_eq : w = u 0 • opMS (circleFCol 0) + u 1 • opMS (circleFCol 1) := by
    simp only [w, ← hcomb, map_add, map_smul]
  have hquad : vecQuad circleH u = ⟪w, w⟫ := by
    rw [hw_eq]
    simp only [vecQuad, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, circleH,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.star_def]
    ring
  have hself : ⟪w, w⟫ = (((‖w‖ ^ 2 : ℝ)) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  refine ⟨hu, hhu_mem, hquad.trans hself, ?_⟩
  rw [hquad, hself, Complex.ofReal_re]

lemma isPD_circleH : IsPD circleH := by
  have hH : circleH.IsHermitian := by
    ext j k
    simp only [conjTranspose_apply, circleH, RCLike.star_def, inner_conj_symm]
  refine ⟨hH, fun u hu_ne => ?_⟩
  rcases vecQuad_circleH_eq_norm_sq u with ⟨hu, hhu_mem, _, hre⟩
  rw [hre]
  -- Lower bound `‖opMS (constH2 u - hu)‖²` by `(19/20) ∑_i ‖u_i‖² > 0` via Parseval!
  let diff := constH2 u - hu
  have hnorm_eq : ‖opMS diff‖ ^ 2 =
      ∫ x : Circle1, (vecQuad (circleTildeW x) (fun i => (diff i : Circle1 → ℂ) x)).re ∂haar1 := by
    have h1 : (⟪opMS diff, opMS diff⟫).re = ‖opMS diff‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h1, inner_opMS_eq_integral_tildeW]
    have hint : Integrable (fun x : Circle1 =>
        ∑ j : Fin 2, star ((diff j : Circle1 → ℂ) x) *
          (∑ k : Fin 2, circleTildeW x j k * (diff k : Circle1 → ℂ) x)) haar1 := by
      have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS diff 0) (opMS diff 0)).add
        (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS diff 1) (opMS diff 1))
      refine h.congr ?_
      filter_upwards [opMS_apply_coeFn diff 0, opMS_apply_coeFn diff 1] with x h0 h1
      simp only [Pi.add_apply, RCLike.inner_apply, h0, h1, Fin.sum_univ_two,
        map_add, map_mul, RCLike.star_def]
      have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
      have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
        have hpq := congrFun (congrFun hSH.eq q) p
        simpa [conjTranspose_apply, RCLike.star_def] using hpq
      rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
      have hw00 := congrFun (congrFun hS2 0) 0
      have hw01 := congrFun (congrFun hS2 0) 1
      have hw10 := congrFun (congrFun hS2 1) 0
      have hw11 := congrFun (congrFun hS2 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
      rw [← hw00, ← hw01, ← hw10, ← hw11]
      ring
    have hcomm : (∫ x : Circle1,
        (∑ j : Fin 2, star ((diff j : Circle1 → ℂ) x) *
          (∑ k : Fin 2, circleTildeW x j k * (diff k : Circle1 → ℂ) x)) ∂haar1).re =
        ∫ x : Circle1,
          (∑ j : Fin 2, star ((diff j : Circle1 → ℂ) x) *
            (∑ k : Fin 2, circleTildeW x j k * (diff k : Circle1 → ℂ) x)).re ∂haar1 := by
      simpa using (Complex.reCLM.integral_comp_comm hint).symm
    rw [hcomm]
    rfl
  rw [hnorm_eq]
  have hint_diff : ∀ i : Fin 2, Integrable (fun x : Circle1 => ‖(diff i : Circle1 → ℂ) x‖ ^ 2) haar1 := by
    intro i
    have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (diff i) (diff i)).re
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hint_quad : Integrable (fun x : Circle1 =>
      (vecQuad (circleTildeW x) (fun i => (diff i : Circle1 → ℂ) x)).re) haar1 := by
    have h := ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS diff 0) (opMS diff 0)).add
      (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS diff 1) (opMS diff 1))).re
    refine h.congr ?_
    filter_upwards [opMS_apply_coeFn diff 0, opMS_apply_coeFn diff 1] with x h0 h1
    change (⟪((opMS diff).ofLp 0 : Circle1 → ℂ) x, ((opMS diff).ofLp 0 : Circle1 → ℂ) x⟫ +
        ⟪((opMS diff).ofLp 1 : Circle1 → ℂ) x, ((opMS diff).ofLp 1 : Circle1 → ℂ) x⟫).re =
      (vecQuad (circleTildeW x) (fun i => (diff i : Circle1 → ℂ) x)).re
    congr 1
    rw [RCLike.inner_apply, RCLike.inner_apply, h0, h1]
    simp only [Fin.sum_univ_two, map_add, map_mul, vecQuad, mulVec, dotProduct, Pi.star_apply,
      RCLike.star_def]
    have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
    have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
      have hpq := congrFun (congrFun hSH.eq q) p
      simpa [conjTranspose_apply, RCLike.star_def] using hpq
    rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
    have hw00 := congrFun (congrFun hS2 0) 0
    have hw01 := congrFun (congrFun hS2 0) 1
    have hw10 := congrFun (congrFun hS2 1) 0
    have hw11 := congrFun (congrFun hS2 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
    rw [← hw00, ← hw01, ← hw10, ← hw11]
    ring
  have hge1 : (19 / 20 : ℝ) * (‖diff 0‖ ^ 2 + ‖diff 1‖ ^ 2) ≤
      ∫ x : Circle1, (vecQuad (circleTildeW x) (fun i => (diff i : Circle1 → ℂ) x)).re ∂haar1 := by
    rw [l2_norm_sq_eq_integral (diff 0), l2_norm_sq_eq_integral (diff 1),
      ← integral_add (hint_diff 0) (hint_diff 1), ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => by
        have := sq_nonneg ‖(diff 0 : Circle1 → ℂ) x‖
        have := sq_nonneg ‖(diff 1 : Circle1 → ℂ) x‖
        positivity)
      hint_quad
      (Filter.Eventually.of_forall fun x => by
        simpa [Fin.sum_univ_two] using tildeW_quad_ge x (fun i => (diff i : Circle1 → ℂ) x))
  -- By Parseval, `‖diff i‖² ≥ ‖fourierCoeff (diff i) 0‖² = ‖u i‖²`!
  have hmode0 : ∀ i : Fin 2, ‖u i‖ ^ 2 ≤ ‖diff i‖ ^ 2 := by
    intro i
    rw [l2_norm_sq_eq_integral (diff i)]
    have hparseval := @hasSum_sq_fourierCoeff (1 : ℝ) instFactZeroLtOne (diff i)
    have h0_eq : fourierCoeff (diff i : Circle1 → ℂ) 0 = u i := by
      have hcoe : (diff i : Circle1 → ℂ) =ᵐ[haar1]
          fun x => u i - (hu i : Circle1 → ℂ) x := by
        filter_upwards [Lp.coeFn_sub ((constH2 u).ofLp i) (hu.ofLp i),
          constH2_apply_coeFn u i] with x hx1 hx2
        change (((constH2 u).ofLp i - hu.ofLp i : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
        rw [hx1, Pi.sub_apply, hx2]
      rw [congrFun (fourierCoeff_congr_ae hcoe) 0]
      have hsub : (fun x : Circle1 => u i - (hu i : Circle1 → ℂ) x) =
          (fun _ => u i) + (-((hu i : Circle1 → ℂ))) := by
        ext x; simp [sub_eq_add_neg]
      rw [hsub, congrFun (fourierCoeff.add (integrable_const (u i))
          (((Lp.memLp (hu i)).integrable one_le_two).neg)) 0,
        Pi.add_apply, fourierCoeff_const_circle1]
      have hneg0 : fourierCoeff (-((hu i : Circle1 → ℂ))) 0 = 0 := by
        have : (-((hu i : Circle1 → ℂ))) =
            fun x => (-1 : ℂ) * (hu i : Circle1 → ℂ) x := by ext x; simp
        rw [this, fourierCoeff.const_mul,
          (mem_posFreqSubmodule1_iff (hu i)).mp (hhu_mem i) 0 le_rfl, mul_zero]
      simp [hneg0]
    have hsingle : ‖fourierCoeff (diff i : Circle1 → ℂ) 0‖ ^ 2 ≤
        ∫ t : Circle1, ‖(diff i : Circle1 → ℂ) t‖ ^ 2 ∂haar1 := by
      rw [← hparseval.tsum_eq]
      exact Summable.le_tsum hparseval.summable 0 (fun n _ => sq_nonneg _)
    rwa [h0_eq] at hsingle
  have hu_pos : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
    have ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hi)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hi))
  have h0 := hmode0 0
  have h1 := hmode0 1
  linarith

lemma isPD_circleM : IsPD circleM := by
  unfold circleM
  have hc : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  refine ⟨isHermitian_real_smul (1 / Real.sqrt 2) isPD_circleH.1, fun v hv => ?_⟩
  have hq : vecQuad ((((1 / Real.sqrt 2 : ℝ)) : ℂ) • circleH) v =
      (((1 / Real.sqrt 2 : ℝ)) : ℂ) * vecQuad circleH v := by
    simp [vecQuad, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hq]
  have him : (vecQuad circleH v).im = 0 := vecQuad_im_zero_of_hermitian isPD_circleH.1 v
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  exact mul_pos hc (isPD_circleH.2 v hv)

/-- Matrix representative `F(x)` of `circleFCol` and `Ψ(x) = W̃(x) F(x)` on `Circle1`. -/
def circleFMat (x : Circle1) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i k => ((circleFCol k) i : Circle1 → ℂ) x

def circlePsiMat (x : Circle1) : Matrix (Fin 2) (Fin 2) ℂ :=
  circleTildeW x * circleFMat x

/-- 2D Matrix Helson–Lowdenslager Theorem:
    1) every entry of `circleFMat` is bounded analytic with 0-th mode `I_2`;
    2) every entry of `circlePsiMat = circleTildeW * circleFMat` is bounded co-analytic with 0-th mode `circleH`;
    3) `circleFMat(x)ᴴ * circleTildeW(x) * circleFMat(x) = circleH` a.e. on `Circle1`! -/
lemma circleFMat_helson_lowdenslager :
    (∀ i k : Fin 2, IsBoundedAnalytic (fun x => circleFMat x i k) ∧
      fourierCoeff (fun x => circleFMat x i k) 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) i k) ∧
    (∀ j k : Fin 2, IsBoundedCoanalytic (fun x => circlePsiMat x j k) ∧
      fourierCoeff (fun x => circlePsiMat x j k) 0 = circleH j k) ∧
    (∀ᵐ x ∂haar1, (circleFMat x)ᴴ * circleTildeW x * circleFMat x = circleH) := by
  let hcol : Fin 2 → H2Circle := fun k =>
    opMSInv (weightedPosFreqSubmodule2.starProjection (opMS (constH2 (Pi.single k 1))))
  have hhcol_mem : ∀ k : Fin 2, hcol k ∈ posFreqSubmodule2 := fun k =>
    weightedPosFreqSubmodule2.starProjection_apply_mem (opMS (constH2 (Pi.single k 1)))
  -- Mode properties of `circleFMat`:
  have hF_mode : ∀ i k : Fin 2, ∀ m : ℤ, m ≤ 0 →
      fourierCoeff (fun x => circleFMat x i k) m =
        if m = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) i k else 0 := by
    intro i k m hm
    let δik : ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) i k
    change fourierCoeff (fun x => circleFMat x i k) m = if m = 0 then δik else 0
    have hcoe : (fun x => circleFMat x i k) =ᵐ[haar1]
        fun x => δik - ((hcol k) i : Circle1 → ℂ) x := by
      filter_upwards [Lp.coeFn_sub ((constH2 (Pi.single k 1)).ofLp i) ((hcol k).ofLp i),
        constH2_apply_coeFn (Pi.single k (1 : ℂ)) i] with x hx1 hx2
      change (((constH2 (Pi.single k 1)).ofLp i - (hcol k).ofLp i : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
      rw [hx1, Pi.sub_apply, hx2]
      congr 1
      fin_cases i <;> fin_cases k <;> simp [δik]
    rw [congrFun (fourierCoeff_congr_ae hcoe) m]
    have hsub : (fun x : Circle1 => δik - ((hcol k) i : Circle1 → ℂ) x) =
        (fun _ => δik) + (-(((hcol k) i : Circle1 → ℂ))) := by
      ext x; simp [sub_eq_add_neg]
    rw [hsub, congrFun (fourierCoeff.add (integrable_const δik)
        (((Lp.memLp ((hcol k) i)).integrable one_le_two).neg)) m,
      Pi.add_apply, fourierCoeff_const_circle1]
    have hneg : fourierCoeff (-(((hcol k) i : Circle1 → ℂ))) m = 0 := by
      have : (-(((hcol k) i : Circle1 → ℂ))) =
          fun x => (-1 : ℂ) * ((hcol k) i : Circle1 → ℂ) x := by ext x; simp
      rw [this, fourierCoeff.const_mul,
        (mem_posFreqSubmodule1_iff ((hcol k) i)).mp (hhcol_mem k i) m hm, mul_zero]
    rw [hneg, add_zero]
  -- Mode properties of `circlePsiMat`:
  have hPsi_co : ∀ j k : Fin 2, ∀ m : ℤ, 0 < m →
      fourierCoeff (fun x => circlePsiMat x j k) m = 0 := by
    intro j k m hm
    let fm : Lp ℂ 2 haar1 := @fourierLp (1 : ℝ) instFactZeroLtOne 2 _ m
    let g : H2Circle := WithLp.toLp 2 (fun i : Fin 2 => if i = j then fm else 0)
    have hg_pos : g ∈ posFreqSubmodule2 := by
      intro i
      rw [mem_posFreqSubmodule1_iff]
      intro n hn
      change fourierCoeff ((if i = j then fm else (0 : Lp ℂ 2 haar1) : Lp ℂ 2 haar1) : Circle1 → ℂ) n = 0
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
        have horth_f := @orthonormal_fourier (1 : ℝ) instFactZeroLtOne
        rw [orthonormal_iff_ite] at horth_f
        rw [horth_f n m]
        have hnm : n ≠ m := by omega
        simp [hnm]
      · simp only [hij, ↓reduceIte]
        have h0 : fourierCoeff ((0 : Lp ℂ 2 haar1) : Circle1 → ℂ) n =
            fourierCoeff (fun _ : Circle1 => (0 : ℂ)) n :=
          congrFun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 haar1)) n
        rw [h0, fourierCoeff_const_circle1]; simp
    have h0 := circleFCol_orth k g hg_pos
    rw [inner_opMS_eq_integral_tildeW] at h0
    rw [← h0]
    simp only [fourierCoeff, smul_eq_mul, circlePsiMat, Matrix.mul_apply, circleFMat]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 m, Lp.coeFn_zero ℂ 2 haar1] with x hxf hx0
    symm
    rw [Finset.sum_eq_single j
      (fun i _ hij => by
        have hgi : g.ofLp i = 0 := by simp [g, hij]
        rw [hgi, hx0, Pi.zero_apply, star_zero, zero_mul])
      (fun hj => False.elim (hj (Finset.mem_univ j)))]
    have hgj : g.ofLp j = fm := by simp [g]
    rw [hgj, hxf, RCLike.star_def, ← fourier_neg]
  have hPsi_zero : ∀ j k : Fin 2,
      fourierCoeff (fun x => circlePsiMat x j k) 0 = circleH j k := by
    intro j k
    have hej_eq : ⟪opMS (constH2 (Pi.single j 1)), opMS (circleFCol k)⟫ = circleH j k := by
      unfold circleH
      have hsplit : opMS (constH2 (Pi.single j 1)) = opMS (circleFCol j) + opMS (hcol j) := by
        simp [circleFCol, hcol, map_sub]
      rw [hsplit, inner_add_left, circleFCol_orth k (hcol j) (hhcol_mem j), add_zero]
    rw [← hej_eq, inner_opMS_eq_integral_tildeW]
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, circlePsiMat, Matrix.mul_apply,
      circleFMat]
    refine integral_congr_ae ?_
    filter_upwards [constH2_apply_coeFn (Pi.single j (1 : ℂ)) 0,
      constH2_apply_coeFn (Pi.single j (1 : ℂ)) 1] with x hc0 hc1
    simp only [Fin.sum_univ_two, hc0, hc1]
    fin_cases j <;> simp
  -- Prove `circleFMat(x)ᴴ * circleTildeW(x) * circleFMat(x) = circleH` a.e.!
  have hHL_entry : ∀ j k : Fin 2,
      (fun x : Circle1 => ((circleFMat x)ᴴ * circleTildeW x * circleFMat x) j k) =ᵐ[haar1]
        fun _ => circleH j k := by
    intro j k
    let G : Circle1 → ℂ := fun x => ((circleFMat x)ᴴ * circleTildeW x * circleFMat x) j k
    have hG_expand : ∀ x : Circle1,
        G x = ∑ i : Fin 2, star (((circleFCol j) i : Circle1 → ℂ) x) *
          (∑ l : Fin 2, circleTildeW x i l * ((circleFCol k) l : Circle1 → ℂ) x) := by
      intro x
      simp only [G, Matrix.mul_apply, conjTranspose_apply, circleFMat, Fin.sum_univ_two]
      ring
    have hG_int : Integrable G haar1 := by
      have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS (circleFCol j) 0)
        (opMS (circleFCol k) 0)).add
        (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS (circleFCol j) 1)
          (opMS (circleFCol k) 1))
      refine h.congr ?_
      filter_upwards [opMS_apply_coeFn (circleFCol j) 0, opMS_apply_coeFn (circleFCol j) 1,
        opMS_apply_coeFn (circleFCol k) 0, opMS_apply_coeFn (circleFCol k) 1] with x ha0 ha1 hb0 hb1
      simp only [Pi.add_apply, RCLike.inner_apply, ha0, ha1, hb0, hb1, hG_expand,
        Fin.sum_univ_two, map_add, map_mul, RCLike.star_def]
      have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
      have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
        have hpq := congrFun (congrFun hSH.eq q) p
        simpa [conjTranspose_apply, RCLike.star_def] using hpq
      rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
      have hw00 := congrFun (congrFun hS2 0) 0
      have hw01 := congrFun (congrFun hS2 0) 1
      have hw10 := congrFun (congrFun hS2 1) 0
      have hw11 := congrFun (congrFun hS2 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
      rw [← hw00, ← hw01, ← hw10, ← hw11]
      ring
    -- Show `fourierCoeff G m = 0` for `m > 0` for ANY pair `(j, k)`!
    have hG_pos : ∀ (j' k' : Fin 2) (m : ℤ), 0 < m →
        fourierCoeff (fun x => ((circleFMat x)ᴴ * circleTildeW x * circleFMat x) j' k') m = 0 := by
      intro j' k' m hm
      have hfm_bdd : ∀ x : Circle1, ‖fourier m x‖ ≤ 1 := fun x => by
        rw [fourier_apply, Circle.norm_coe]
      let Mfm := mulL2 (fourier m) (fourier m).continuous.aestronglyMeasurable 1 zero_le_one hfm_bdd
      let g : H2Circle := WithLp.toLp 2 (fun i : Fin 2 => Mfm ((circleFCol j') i))
      have hg_pos : g ∈ posFreqSubmodule2 := by
        intro i
        rw [mem_posFreqSubmodule1_iff]
        intro n hn
        change fourierCoeff (Mfm ((circleFCol j') i) : Circle1 → ℂ) n = 0
        rw [congrFun (fourierCoeff_congr_ae
          (mulL2_coeFn (fourier m) (fourier m).continuous.aestronglyMeasurable
            1 zero_le_one hfm_bdd ((circleFCol j') i))) n]
        have hshift : fourierCoeff (fun x => fourier m x * ((circleFCol j') i : Circle1 → ℂ) x) n =
            fourierCoeff (fun x => circleFMat x i j') (n - m) := by
          simp only [fourierCoeff, smul_eq_mul, circleFMat]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← mul_assoc, ← fourier_add]
          have : -n + m = -(n - m) := by ring
          rw [this]
        rw [hshift]
        have hnm_lt : n - m < 0 := by omega
        have hmode := hF_mode i j' (n - m) (le_of_lt hnm_lt)
        simpa [ne_of_lt hnm_lt] using hmode
      have h0 := circleFCol_orth k' g hg_pos
      rw [inner_opMS_eq_integral_tildeW] at h0
      rw [← h0]
      simp only [fourierCoeff, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply, circleFMat]
      refine integral_congr_ae ?_
      filter_upwards [mulL2_coeFn (fourier m) (fourier m).continuous.aestronglyMeasurable
          1 zero_le_one hfm_bdd ((circleFCol j').ofLp 0),
        mulL2_coeFn (fourier m) (fourier m).continuous.aestronglyMeasurable
          1 zero_le_one hfm_bdd ((circleFCol j').ofLp 1)] with x hx0 hx1
      have hg0 : g.ofLp 0 = Mfm ((circleFCol j').ofLp 0) := rfl
      have hg1 : g.ofLp 1 = Mfm ((circleFCol j').ofLp 1) := rfl
      have hx0' : (Mfm ((circleFCol j').ofLp 0) : Circle1 → ℂ) x =
          fourier m x * ((circleFCol j').ofLp 0 : Circle1 → ℂ) x := hx0
      have hx1' : (Mfm ((circleFCol j').ofLp 1) : Circle1 → ℂ) x =
          fourier m x * ((circleFCol j').ofLp 1 : Circle1 → ℂ) x := hx1
      simp only [Fin.sum_univ_two, hg0, hg1, hx0', hx1', map_mul, RCLike.star_def, ← fourier_neg]
      ring
    have hG_all : ∀ m : ℤ, m ≠ 0 → fourierCoeff G m = 0 := by
      intro m hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hG_herm : G = fun x =>
            star (((circleFMat x)ᴴ * circleTildeW x * circleFMat x) k j) := by
          ext x
          have hM : ((circleFMat x)ᴴ * circleTildeW x * circleFMat x).IsHermitian := by
            rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
              conjTranspose_conjTranspose, (tildeW_isHermitian x).eq, Matrix.mul_assoc]
          have hjk := congrFun (congrFun hM.eq j) k
          simpa [G, conjTranspose_apply] using hjk.symm
        rw [hG_herm, fourierCoeff_star, hG_pos k j (-m) (by omega), star_zero]
      · exact hG_pos j k m hgt
    have hG_zero : fourierCoeff G 0 = circleH j k := by
      unfold circleH
      rw [inner_opMS_eq_integral_tildeW]
      simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, hG_expand]
    rw [← hG_zero]
    exact ae_eq_const_of_fourierCoeff_ne_zero hG_int hG_all
  have hHL_mat : ∀ᵐ x ∂haar1, (circleFMat x)ᴴ * circleTildeW x * circleFMat x = circleH := by
    filter_upwards [hHL_entry 0 0, hHL_entry 0 1, hHL_entry 1 0, hHL_entry 1 1]
      with x h00 h01 h10 h11
    ext j k
    fin_cases j <;> fin_cases k
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  -- Essential boundedness of `circleFMat` and `circlePsiMat` from `hHL_mat` + `tildeW_quad_ge`!
  have hF_bdd : ∀ i k : Fin 2, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂haar1, ‖circleFMat x i k‖ ≤ B := by
    intro i k
    let Bk : ℝ := Real.sqrt (max 0 ((20 / 19 : ℝ) * (circleH k k).re))
    refine ⟨Bk, Real.sqrt_nonneg _, ?_⟩
    filter_upwards [hHL_mat] with x hx
    have hkk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M k k).re) hx
    have hquad_eq : (((circleFMat x)ᴴ * circleTildeW x * circleFMat x) k k).re =
        (vecQuad (circleTildeW x) (fun l => circleFMat x l k)).re := by
      congr 1
      simp only [Matrix.mul_apply, conjTranspose_apply, vecQuad, mulVec,
        dotProduct, Pi.star_apply, Fin.sum_univ_two]
      ring
    rw [hquad_eq] at hkk
    have hge := tildeW_quad_ge x (fun l => circleFMat x l k)
    rw [hkk] at hge
    have hi_le : ‖circleFMat x i k‖ ^ 2 ≤ ∑ l : Fin 2, ‖circleFMat x l k‖ ^ 2 :=
      Finset.single_le_sum (f := fun l : Fin 2 => ‖circleFMat x l k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq_le : ‖circleFMat x i k‖ ^ 2 ≤ max 0 ((20 / 19 : ℝ) * (circleH k k).re) := by
      refine le_trans ?_ (le_max_right 0 _)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (circleFMat x i k))]
    exact Real.sqrt_le_sqrt hsq_le
  have htildeW_bdd : ∀ x : Circle1, ∀ j i : Fin 2, ‖circleTildeW x j i‖ ≤ 2 := by
    intro x j i
    obtain ⟨t, _, _, hW⟩ := tildeW_three_branches x
    rw [hW]
    split_ifs
    · fin_cases j <;> fin_cases i <;> simp [P_alt, pauliZ, mat2] <;> norm_num
    · fin_cases j <;> fin_cases i <;> simp [Q_alt, pauliX, mat2] <;> norm_num
    · fin_cases j <;> fin_cases i <;> simp
  have htildeW_meas : ∀ j i : Fin 2, AEStronglyMeasurable (fun x => circleTildeW x j i) haar1 := by
    intro j i
    unfold circleTildeW circleW
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hm1 : AEStronglyMeasurable (fun x => ((chiQuarter1 x : ℝ) : ℂ)) haar1 :=
      (Complex.continuous_ofReal.measurable.comp measurable_chiQuarter1).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x => ((chiQuarter2 x : ℝ) : ℂ)) haar1 :=
      (Complex.continuous_ofReal.measurable.comp measurable_chiQuarter2).aestronglyMeasurable
    exact aestronglyMeasurable_const.add
      (aestronglyMeasurable_const.mul
        ((hm1.mul aestronglyMeasurable_const).add (hm2.mul aestronglyMeasurable_const)))
  refine ⟨fun i k => ?_, fun j k => ?_, hHL_mat⟩
  · refine ⟨⟨Lp.aestronglyMeasurable ((circleFCol k) i), hF_bdd i k, fun m hm => ?_⟩, ?_⟩
    · simpa [ne_of_lt hm] using hF_mode i k m (le_of_lt hm)
    · simpa using hF_mode i k 0 le_rfl
  · rcases hF_bdd 0 k with ⟨B0, hB0, hae0⟩
    rcases hF_bdd 1 k with ⟨B1, hB1, hae1⟩
    have hPsi_meas : AEStronglyMeasurable (fun x => circlePsiMat x j k) haar1 := by
      simp only [circlePsiMat, Matrix.mul_apply, Fin.sum_univ_two, circleFMat]
      exact ((htildeW_meas j 0).mul (Lp.aestronglyMeasurable ((circleFCol k) 0))).add
        ((htildeW_meas j 1).mul (Lp.aestronglyMeasurable ((circleFCol k) 1)))
    have hPsi_bdd : ∀ᵐ x ∂haar1, ‖circlePsiMat x j k‖ ≤ 2 * B0 + 2 * B1 := by
      filter_upwards [hae0, hae1] with x hx0 hx1
      simp only [circlePsiMat, Matrix.mul_apply, Fin.sum_univ_two]
      calc ‖circleTildeW x j 0 * circleFMat x 0 k + circleTildeW x j 1 * circleFMat x 1 k‖
          ≤ ‖circleTildeW x j 0 * circleFMat x 0 k‖ + ‖circleTildeW x j 1 * circleFMat x 1 k‖ :=
            norm_add_le _ _
        _ = ‖circleTildeW x j 0‖ * ‖circleFMat x 0 k‖ + ‖circleTildeW x j 1‖ * ‖circleFMat x 1 k‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 2 * B0 + 2 * B1 := add_le_add
            (mul_le_mul (htildeW_bdd x j 0) hx0 (norm_nonneg _) (by norm_num))
            (mul_le_mul (htildeW_bdd x j 1) hx1 (norm_nonneg _) (by norm_num))
    exact ⟨⟨hPsi_meas, ⟨2 * B0 + 2 * B1, by linarith, hPsi_bdd⟩, hPsi_co j k⟩, hPsi_zero j k⟩

/-- Inductive `n`-fold tensor lift of `circleFMat`, `circlePsiMat`, and Helson–Lowdenslager! -/
lemma circleFMat_tensorPow_props (n : ℕ) :
    (∀ p q : Fin (2 ^ n), IsBoundedAnalytic (fun x => matTensorPow (circleFMat x) n p q) ∧
      fourierCoeff (fun x => matTensorPow (circleFMat x) n p q) 0 =
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) p q) ∧
    (∀ p q : Fin (2 ^ n), IsBoundedCoanalytic (fun x => matTensorPow (circlePsiMat x) n p q) ∧
      fourierCoeff (fun x => matTensorPow (circlePsiMat x) n p q) 0 =
        (matTensorPow circleH n) p q) ∧
    (∀ᵐ x ∂haar1,
      (matTensorPow (circleFMat x) n)ᴴ * matTensorPow (circleTildeW x) n *
        matTensorPow (circleFMat x) n = matTensorPow circleH n) := by
  have ⟨hF1, hPsi1, hHL1⟩ := circleFMat_helson_lowdenslager
  induction n with
  | zero =>
    refine ⟨fun p q => ?_, fun p q => ?_, Filter.Eventually.of_forall fun x => ?_⟩
    · change IsBoundedAnalytic (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) p q) ∧
        fourierCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) p q) 0 =
          (1 : Matrix (Fin 1) (Fin 1) ℂ) p q
      exact ⟨isBoundedAnalytic_const _, by rw [fourierCoeff_const_circle1]; simp⟩
    · change IsBoundedCoanalytic (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) p q) ∧
        fourierCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) p q) 0 =
          (1 : Matrix (Fin 1) (Fin 1) ℂ) p q
      exact ⟨isBoundedCoanalytic_const _, by rw [fourierCoeff_const_circle1]; simp⟩
    · change (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 1 * 1 = 1
      simp
  | succ n ih =>
    rcases ih with ⟨ihF, ihPsi, ihHL⟩
    refine ⟨fun p q => ?_, fun p q => ?_, ?_⟩
    · let p₁ := (finProdFinEquiv.symm p).1
      let p₂ := (finProdFinEquiv.symm p).2
      let q₁ := (finProdFinEquiv.symm q).1
      let q₂ := (finProdFinEquiv.symm q).2
      have hprod := (ihF p₁ q₁).1.mul (hF1 p₂ q₂).1
      change IsBoundedAnalytic
          (fun x => matTensorPow (circleFMat x) n p₁ q₁ * circleFMat x p₂ q₂) ∧
        fourierCoeff (fun x => matTensorPow (circleFMat x) n p₁ q₁ * circleFMat x p₂ q₂) 0 =
          (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) p q
      refine ⟨hprod.1, ?_⟩
      rw [hprod.2, (ihF p₁ q₁).2, (hF1 p₂ q₂).2]
      have hone : ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₘ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q =
          (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) p q := by
        rw [matTensor_one]; rfl
      rw [← hone]
      exact (matTensor_apply (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) p q).symm
    · let p₁ := (finProdFinEquiv.symm p).1
      let p₂ := (finProdFinEquiv.symm p).2
      let q₁ := (finProdFinEquiv.symm q).1
      let q₂ := (finProdFinEquiv.symm q).2
      have hprod := (ihPsi p₁ q₁).1.mul (hPsi1 p₂ q₂).1
      change IsBoundedCoanalytic
          (fun x => matTensorPow (circlePsiMat x) n p₁ q₁ * circlePsiMat x p₂ q₂) ∧
        fourierCoeff (fun x => matTensorPow (circlePsiMat x) n p₁ q₁ * circlePsiMat x p₂ q₂) 0 =
          (matTensorPow circleH n ⊗ₘ circleH) p q
      refine ⟨hprod.1, ?_⟩
      rw [hprod.2, (ihPsi p₁ q₁).2, (hPsi1 p₂ q₂).2]
      exact (matTensor_apply (matTensorPow circleH n) circleH p q).symm
    · filter_upwards [ihHL, hHL1] with x hx1 hx2
      change (matTensorPow (circleFMat x) n ⊗ₘ circleFMat x)ᴴ *
          (matTensorPow (circleTildeW x) n ⊗ₘ circleTildeW x) *
          (matTensorPow (circleFMat x) n ⊗ₘ circleFMat x) =
        matTensorPow circleH n ⊗ₘ circleH
      rw [matTensor_conjTranspose, matTensor_mul, matTensor_mul, hx1, hx2]

lemma matTensorPow_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, matTensorPow (c • A) n = (c ^ n) • matTensorPow A n
  | 0 => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) = (c ^ 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [pow_zero, one_smul]
  | n + 1 => by
    change matTensorPow (c • A) n ⊗ₘ (c • A) = (c ^ (n + 1)) • (matTensorPow A n ⊗ₘ A)
    rw [matTensorPow_smul c A n]
    ext p q
    simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- Pointwise domination of `vecQuad (W̃(x)^{⊗ n}) w` by `scalarStepWeight (2^n λ_i) x`
    in the unitary eigenbasis `U` of `altSum n = P_alt^{⊗ n} + Q_alt^{⊗ n}`! -/
lemma tildeW_tensorPow_quad_le_step (n : ℕ) (x : Circle1) (w : Fin (2 ^ n) → ℂ) :
    let hΓ := (isPD_altSum n).1
    let U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := hΓ.eigenvectorUnitary
    (vecQuad (matTensorPow (circleTildeW x) n) w).re ≤
      ∑ i : Fin (2 ^ n),
        scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x * ‖(Uᴴ *ᵥ w) i‖ ^ 2 := by
  intro hΓ U
  have hUUh : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hΓ
  have hspec : U * Matrix.diagonal (fun i => ((hΓ.eigenvalues i : ℝ) : ℂ)) * Uᴴ = altSum n :=
    spectral_decomp_eq hΓ
  have hnorm_re : ∀ a : ℂ, (star a * a).re = ‖a‖ ^ 2 := fun a => by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  -- Evaluate `(vecQuad (altSum n) w).re` and `(vecQuad 1 w).re` in terms of `y = Uᴴ *ᵥ w`!
  let y : Fin (2 ^ n) → ℂ := Uᴴ *ᵥ w
  have hw_eq : U *ᵥ y = w := by simp [y, mulVec_mulVec, hUUh]
  have hstar_U : star w ᵥ* U = star y := by
    ext i
    simp [y, vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
  have hquad_alt : (vecQuad (altSum n) w).re =
      ∑ i : Fin (2 ^ n), hΓ.eigenvalues i * ‖y i‖ ^ 2 := by
    conv_lhs => rw [← hspec]
    unfold vecQuad
    have hmul : (U * Matrix.diagonal (fun i => ((hΓ.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *ᵥ w =
        U *ᵥ (Matrix.diagonal (fun i => ((hΓ.eigenvalues i : ℝ) : ℂ)) *ᵥ y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, dotProduct_mulVec, hstar_U]
    simp only [dotProduct, Complex.re_sum, mulVec, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm])
      (fun hi => False.elim (hi (Finset.mem_univ i)))]
    simp only [↓reduceIte, Pi.star_apply]
    have e : star (y i) * (((hΓ.eigenvalues i : ℝ) : ℂ) * y i) =
        ((hΓ.eigenvalues i : ℝ) : ℂ) * (star (y i) * y i) := by ring
    rw [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_re]
  have hquad_one : (vecQuad (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) w).re =
      ∑ i : Fin (2 ^ n), ‖y i‖ ^ 2 := by
    have h1 : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = U * Uᴴ := hUUh.symm
    rw [h1]
    unfold vecQuad
    rw [← mulVec_mulVec, dotProduct_mulVec, hstar_U]
    simp only [y, dotProduct, Complex.re_sum, Pi.star_apply, hnorm_re]
  obtain ⟨t, ht', htx, hW⟩ := tildeW_three_branches x
  subst htx
  rw [hW]
  by_cases h1 : t < (1 / 4 : ℝ)
  · have hlt2 : t < (1 / 2 : ℝ) := by linarith
    simp only [h1, ↓reduceIte]
    simp only [scalarStepWeight, AddCircle.liftIco_coe_apply ht', hlt2, ↓reduceIte]
    rw [matTensorPow_smul]
    have h2pow : ((2 : ℂ) ^ n) = ((((2 : ℝ) ^ n : ℝ)) : ℂ) := by push_cast; rfl
    rw [h2pow]
    have hsmul_re : (vecQuad (((((2 : ℝ) ^ n : ℝ)) : ℂ) • matTensorPow P_alt n) w).re =
        (2 : ℝ) ^ n * (vecQuad (matTensorPow P_alt n) w).re := by
      have him := vecQuad_im_zero_of_hermitian (isPD_matTensorPow isPD_P_alt n).1 w
      unfold vecQuad at him ⊢
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
    rw [hsmul_re]
    have hPle : (vecQuad (matTensorPow P_alt n) w).re ≤ (vecQuad (altSum n) w).re := by
      unfold altSum
      rw [vecQuad_add, Complex.add_re]
      linarith [(isPSD_matTensorPow isPD_Q_alt.isPSD n).2 w]
    calc (2 : ℝ) ^ n * (vecQuad (matTensorPow P_alt n) w).re
        ≤ (2 : ℝ) ^ n * (vecQuad (altSum n) w).re :=
          mul_le_mul_of_nonneg_left hPle (by positivity)
      _ = ∑ i : Fin (2 ^ n), ((2 : ℝ) ^ n * hΓ.eigenvalues i) * ‖y i‖ ^ 2 := by
          rw [hquad_alt, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  · by_cases h2 : t < (1 / 2 : ℝ)
    · simp only [h1, h2, ↓reduceIte]
      simp only [scalarStepWeight, AddCircle.liftIco_coe_apply ht', h2, ↓reduceIte]
      rw [matTensorPow_smul]
      have h2pow : ((2 : ℂ) ^ n) = ((((2 : ℝ) ^ n : ℝ)) : ℂ) := by push_cast; rfl
      rw [h2pow]
      have hsmul_re : (vecQuad (((((2 : ℝ) ^ n : ℝ)) : ℂ) • matTensorPow Q_alt n) w).re =
          (2 : ℝ) ^ n * (vecQuad (matTensorPow Q_alt n) w).re := by
        have him := vecQuad_im_zero_of_hermitian (isPD_matTensorPow isPD_Q_alt n).1 w
        unfold vecQuad at him ⊢
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
      rw [hsmul_re]
      have hQle : (vecQuad (matTensorPow Q_alt n) w).re ≤ (vecQuad (altSum n) w).re := by
        unfold altSum
        rw [vecQuad_add, Complex.add_re]
        linarith [(isPSD_matTensorPow isPD_P_alt.isPSD n).2 w]
      calc (2 : ℝ) ^ n * (vecQuad (matTensorPow Q_alt n) w).re
          ≤ (2 : ℝ) ^ n * (vecQuad (altSum n) w).re :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = ∑ i : Fin (2 ^ n), ((2 : ℝ) ^ n * hΓ.eigenvalues i) * ‖y i‖ ^ 2 := by
            rw [hquad_alt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
    · simp only [h1, h2, ↓reduceIte]
      simp only [scalarStepWeight, AddCircle.liftIco_coe_apply ht', h2, ↓reduceIte,
        matTensorPow_one, one_mul]
      exact le_of_eq hquad_one

/-- **Core Tensor Square-Root Domination Theorem**:
    `circleM^{⊗ n} ≼ₗ (P_alt^{⊗ n} + Q_alt^{⊗ n})^{1/2}` for EVERY `n : ℕ`! -/
theorem circleM_tensorPow_le_sqrt_altSum (n : ℕ) :
    matTensorPow circleM n ≼ₗ matPow (isPD_altSum n).1 (1 / 2) := by
  have hM_H : (matTensorPow circleM n).IsHermitian := (isPD_matTensorPow isPD_circleM n).1
  have hS_H : (matPow (isPD_altSum n).1 (1 / 2)).IsHermitian :=
    isHermitian_matPow (isPD_altSum n).1 (1 / 2)
  refine ⟨hS_H.sub hM_H, fun v => ?_⟩
  rw [vecQuad_sub, Complex.sub_re, sub_nonneg]
  let hΓ := (isPD_altSum n).1
  let U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := hΓ.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := conjTranspose_mul_eigenvectorUnitary hΓ
  have hUUh : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hΓ
  have heig_pos : ∀ i : Fin (2 ^ n), 0 < hΓ.eigenvalues i :=
    fun i => (isPD_altSum n).eigenvalues_pos i
  have hc_pos : ∀ i : Fin (2 ^ n), 0 < (2 : ℝ) ^ n * hΓ.eigenvalues i :=
    fun i => mul_pos (by positivity) (heig_pos i)
  choose f hf_an hf_0 hf_int_le using fun i : Fin (2 ^ n) =>
    exists_bounded_analytic_scalar_step (hc_pos i)
  let y : Fin (2 ^ n) → ℂ := Uᴴ *ᵥ v
  let g : Circle1 → Fin (2 ^ n) → ℂ := fun x => U *ᵥ (fun i => f i x * y i)
  -- Each coordinate `g(·) p` is bounded analytic with 0-th Fourier mode `v p`!
  have hg_an : ∀ p : Fin (2 ^ n), IsBoundedAnalytic (fun x => g x p) := by
    intro p
    have heq : (fun x : Circle1 => g x p) =
        fun x => ∑ i : Fin (2 ^ n), (U p i * y i) * f i x := by
      ext x
      simp only [g, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact isBoundedAnalytic_finset_sum Finset.univ fun i _ => (hf_an i).const_mul (U p i * y i)
  have hg_0 : ∀ p : Fin (2 ^ n), fourierCoeff (fun x => g x p) 0 = v p := by
    intro p
    have heq : (fun x : Circle1 => g x p) =
        ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), fun x => (U p i * y i) * f i x := by
      ext x
      simp only [Finset.sum_apply, g, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, congrFun (fourierCoeff.sum Finset.univ _
      (fun i _ => ((hf_an i).const_mul _).integrable)) 0, Finset.sum_apply]
    simp_rw [fourierCoeff.const_mul, hf_0, mul_one]
    have hv_eq : (U *ᵥ y) p = v p := by
      have : U *ᵥ y = v := by simp [y, mulVec_mulVec, hUUh]
      rw [this]
    simpa [mulVec, dotProduct] using hv_eq
  -- Apply `circleFMat_tensorPow_props n` and Pythagorean super-optimality!
  have ⟨hFn, hPsin, hHLn⟩ := circleFMat_tensorPow_props n
  let g₀ : Circle1 → Fin (2 ^ n) → ℂ := fun x => matTensorPow (circleFMat x) n *ᵥ v
  let δ : Circle1 → Fin (2 ^ n) → ℂ := fun x p => g x p - g₀ x p
  let ψv : Circle1 → Fin (2 ^ n) → ℂ := fun x => matTensorPow (circlePsiMat x) n *ᵥ v
  have hψv_eq : ∀ x : Circle1, ψv x = matTensorPow (circleTildeW x) n *ᵥ g₀ x := fun x => by
    simp only [ψv, g₀, circlePsiMat, ← matTensorPow_mul, mulVec_mulVec]
  have hg₀_an : ∀ p : Fin (2 ^ n), IsBoundedAnalytic (fun x => g₀ x p) := fun p => by
    have heq : (fun x : Circle1 => g₀ x p) =
        fun x => ∑ q : Fin (2 ^ n), v q * matTensorPow (circleFMat x) n p q := by
      ext x
      simp only [g₀, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [heq]
    exact isBoundedAnalytic_finset_sum Finset.univ fun q _ => (hFn p q).1.const_mul (v q)
  have hg₀_0 : ∀ p : Fin (2 ^ n), fourierCoeff (fun x => g₀ x p) 0 = v p := fun p => by
    have heq : (fun x : Circle1 => g₀ x p) =
        ∑ q ∈ (Finset.univ : Finset (Fin (2 ^ n))),
          fun x => v q * matTensorPow (circleFMat x) n p q := by
      ext x
      simp only [Finset.sum_apply, g₀, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [heq, congrFun (fourierCoeff.sum Finset.univ _
      (fun q _ => ((hFn p q).1.const_mul _).integrable)) 0, Finset.sum_apply]
    simp_rw [fourierCoeff.const_mul]
    have hsum1 : (∑ q : Fin (2 ^ n), v q *
        fourierCoeff (fun x => matTensorPow (circleFMat x) n p q) 0) = v p := by
      have : (∑ q : Fin (2 ^ n), v q *
          fourierCoeff (fun x => matTensorPow (circleFMat x) n p q) 0) =
          ∑ q : Fin (2 ^ n), v q * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) p q :=
        Finset.sum_congr rfl fun q _ => by rw [(hFn p q).2]
      rw [this, Finset.sum_eq_single p
        (fun q _ hqp => by simp [Matrix.one_apply_ne (Ne.symm hqp)])
        (fun hp => False.elim (hp (Finset.mem_univ p)))]
      simp
    exact hsum1
  have hψv_co : ∀ p : Fin (2 ^ n), IsBoundedCoanalytic (fun x => ψv x p) := fun p => by
    have heq : (fun x : Circle1 => ψv x p) =
        ∑ q ∈ (Finset.univ : Finset (Fin (2 ^ n))),
          fun x => matTensorPow (circlePsiMat x) n p q * v q := by
      ext x; simp [ψv, mulVec, dotProduct]
    -- Prove by induction or direct bound + mode sum!
    have hterm_co : ∀ q : Fin (2 ^ n),
        IsBoundedCoanalytic (fun x => matTensorPow (circlePsiMat x) n p q * v q) := fun q =>
      ((hPsin p q).1.mul (isBoundedCoanalytic_const (v q))).1
    -- Sum of bounded coanalytic functions over `Fin (2 ^ n)`:
    have hfin_co : ∀ (s : Finset (Fin (2 ^ n))),
        IsBoundedCoanalytic (fun x => ∑ q ∈ s, matTensorPow (circlePsiMat x) n p q * v q) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isBoundedCoanalytic_const 0
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_co a).add ih
    simpa [ψv, mulVec, dotProduct] using hfin_co Finset.univ
  -- Orthogonality `∫ star (δ x p) * ψv x p ∂haar1 = 0` for each `p`!
  have horth_p : ∀ p : Fin (2 ^ n),
      ∫ x : Circle1, star (δ x p) * ψv x p ∂haar1 = 0 := by
    intro p
    have hδ_mem : MemLp (fun x => δ x p) 2 haar1 :=
      (hg_an p).memLp_two.sub (hg₀_an p).memLp_two
    have hδ_pos : ∀ m : ℤ, m ≤ 0 → fourierCoeff (fun x => δ x p) m = 0 := by
      intro m hm
      have hsub : (fun x : Circle1 => δ x p) =
          (fun x => g x p) + (-(fun x => g₀ x p)) := by
        ext x; simp [δ, sub_eq_add_neg]
      rw [hsub, congrFun (fourierCoeff.add (hg_an p).integrable (hg₀_an p).integrable.neg) m,
        Pi.add_apply]
      have hneg : fourierCoeff (-(fun x => g₀ x p)) m = -fourierCoeff (fun x => g₀ x p) m := by
        have : (-(fun x : Circle1 => g₀ x p)) = fun x => (-1 : ℂ) * g₀ x p := by ext x; simp
        rw [this, fourierCoeff.const_mul]; ring
      rw [hneg]
      by_cases hm0 : m = 0
      · subst hm0; rw [hg_0 p, hg₀_0 p, add_neg_cancel]
      · rw [(hg_an p).2.2 m (by omega), (hg₀_an p).2.2 m (by omega)]; simp
    exact integral_conj_posFreq_mul_coanalytic hδ_mem (hψv_co p).memLp_two hδ_pos (hψv_co p).2.2
  -- Expand `(vecQuad (W̃(x)^{⊗ n}) (g x)).re` around `g₀ x + δ x`!
  have hWn_psd : ∀ x : Circle1, IsPSD (matTensorPow (circleTildeW x) n) := fun x => by
    obtain ⟨t, _, _, hW⟩ := tildeW_three_branches x
    rw [hW]
    split_ifs
    · exact isPSD_matTensorPow isPD_two_smul_P_alt.isPSD n
    · exact isPSD_matTensorPow isPD_two_smul_Q_alt.isPSD n
    · exact isPSD_matTensorPow (isPSD_one 2) n
  have hpointwise_pyth : ∀ x : Circle1,
      (vecQuad (matTensorPow (circleTildeW x) n) (g₀ x)).re +
      2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re ≤
      (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re := by
    intro x
    have hg_split : g x = g₀ x + δ x := by ext p; simp [δ]
    have hW_H : (matTensorPow (circleTildeW x) n).IsHermitian := (hWn_psd x).1
    have hexp : (vecQuad (matTensorPow (circleTildeW x) n) (g₀ x + δ x)).re =
        (vecQuad (matTensorPow (circleTildeW x) n) (g₀ x)).re +
        (vecQuad (matTensorPow (circleTildeW x) n) (δ x)).re +
        2 * (star (δ x) ⬝ᵥ (matTensorPow (circleTildeW x) n *ᵥ g₀ x)).re := by
      unfold vecQuad
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re]
      have hsym : (star (g₀ x) ⬝ᵥ (matTensorPow (circleTildeW x) n *ᵥ δ x)).re =
          (star (δ x) ⬝ᵥ (matTensorPow (circleTildeW x) n *ᵥ g₀ x)).re := by
        have h1 : star (g₀ x) ⬝ᵥ (matTensorPow (circleTildeW x) n *ᵥ δ x) =
            star (star (δ x) ⬝ᵥ (matTensorPow (circleTildeW x) n *ᵥ g₀ x)) := by
          simp only [dotProduct, mulVec, Finset.mul_sum, star_sum, star_mul',
            Pi.star_apply, star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hpq := congrFun (congrFun hW_H.eq q) p
          simp only [conjTranspose_apply] at hpq
          rw [hpq]
          ring
        rw [h1, RCLike.star_def, Complex.conj_re]
      linarith
    rw [hg_split, hexp, ← hψv_eq x]
    have hδ_nn : 0 ≤ (vecQuad (matTensorPow (circleTildeW x) n) (δ x)).re := (hWn_psd x).2 (δ x)
    have hdot : (star (δ x) ⬝ᵥ ψv x) = ∑ p : Fin (2 ^ n), star (δ x p) * ψv x p := rfl
    rw [hdot]
    linarith
  have hg₀_ae : ∀ᵐ x ∂haar1,
      (vecQuad (matTensorPow (circleTildeW x) n) (g₀ x)).re =
      (vecQuad (matTensorPow circleH n) v).re := by
    filter_upwards [hHLn] with x hx
    have h1 : vecQuad (matTensorPow (circleTildeW x) n) (g₀ x) =
        vecQuad ((matTensorPow (circleFMat x) n)ᴴ * matTensorPow (circleTildeW x) n *
          matTensorPow (circleFMat x) n) v := by
      unfold vecQuad
      simp only [g₀, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec]
      have hst : star (matTensorPow (circleFMat x) n *ᵥ v) =
          star v ᵥ* (matTensorPow (circleFMat x) n)ᴴ := by
        exact star_mulVec (matTensorPow (circleFMat x) n) v
      rw [hst]
    rw [h1, hx]
  -- Integrate `hpointwise_pyth` over `Circle1`!
  have hint_cross : ∀ p : Fin (2 ^ n),
      Integrable (fun x : Circle1 => (star (δ x p) * ψv x p).re) haar1 := fun p => by
    have hδL2 : MemLp (fun x => δ x p) 2 haar1 := (hg_an p).memLp_two.sub (hg₀_an p).memLp_two
    have hψL2 : MemLp (fun x => ψv x p) 2 haar1 := (hψv_co p).memLp_two
    have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hδL2.toLp _) (hψL2.toLp _)).re
    refine h.congr ?_
    filter_upwards [hδL2.coeFn_toLp, hψL2.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2, RCLike.star_def, mul_comm]; rfl
  have hint_cross_sum : Integrable (fun x : Circle1 =>
      2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re) haar1 := by
    have : (fun x : Circle1 => 2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re) =
        fun x => 2 * ∑ p : Fin (2 ^ n), (star (δ x p) * ψv x p).re := by
      ext x; rw [Complex.re_sum]
    rw [this]
    exact (integrable_finsetSum Finset.univ fun p _ => hint_cross p).const_mul 2
  have hint_cross_zero : ∫ x : Circle1,
      2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re ∂haar1 = 0 := by
    have : (fun x : Circle1 => 2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re) =
        fun x => 2 * ∑ p : Fin (2 ^ n), (star (δ x p) * ψv x p).re := by
      ext x; rw [Complex.re_sum]
    rw [this, integral_const_mul, integral_finsetSum Finset.univ fun p _ => hint_cross p]
    have hsum0 : ∑ p : Fin (2 ^ n), ∫ x : Circle1, (star (δ x p) * ψv x p).re ∂haar1 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hδL2 : MemLp (fun x => δ x p) 2 haar1 := (hg_an p).memLp_two.sub (hg₀_an p).memLp_two
      have hψL2 : MemLp (fun x => ψv x p) 2 haar1 := (hψv_co p).memLp_two
      have hc_int : Integrable (fun x : Circle1 => star (δ x p) * ψv x p) haar1 := by
        have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hδL2.toLp _) (hψL2.toLp _)
        refine h.congr ?_
        filter_upwards [hδL2.coeFn_toLp, hψL2.coeFn_toLp] with x hx1 hx2
        rw [RCLike.inner_apply, hx1, hx2, RCLike.star_def, mul_comm]
      have hre : ∫ x : Circle1, (star (δ x p) * ψv x p).re ∂haar1 =
          (∫ x : Circle1, star (δ x p) * ψv x p ∂haar1).re := by
        simpa using (Complex.reCLM.integral_comp_comm hc_int)
      rw [hre, horth_p p, Complex.zero_re]
    rw [hsum0, mul_zero]
  -- Upper bound `(vecQuad (W̃(x)^{⊗ n}) (g x)).re` by step-weight sum and verify integrability!
  have hUhy_g : ∀ (x : Circle1) (i : Fin (2 ^ n)), (Uᴴ *ᵥ g x) i = f i x * y i := by
    intro x i
    simp only [g, mulVec_mulVec, hUhU, one_mulVec]
  have hg_step_le : ∀ x : Circle1,
      (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re ≤
      ∑ i : Fin (2 ^ n),
        (‖f i x‖ ^ 2 * scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x) * ‖y i‖ ^ 2 := by
    intro x
    have hle := tildeW_tensorPow_quad_le_step n x (g x)
    refine le_trans hle (Finset.sum_le_sum fun i _ => ?_)
    rw [hUhy_g x i, norm_mul, mul_pow]
    linarith
  have hint_step_i : ∀ i : Fin (2 ^ n),
      Integrable (fun x : Circle1 =>
        (‖f i x‖ ^ 2 * scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x) * ‖y i‖ ^ 2) haar1 := by
    intro i
    have hfi2 : Integrable (fun x : Circle1 => ‖f i x‖ ^ 2) haar1 := by
      have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hf_an i).memLp_two.toLp _)
        ((hf_an i).memLp_two.toLp _)).re
      refine h.congr ?_
      filter_upwards [(hf_an i).memLp_two.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
    have hw_meas : AEStronglyMeasurable
        (scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i)) haar1 :=
      (measurable_scalarStepWeight _).aestronglyMeasurable
    have hprod : Integrable (fun x : Circle1 =>
        scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x * ‖f i x‖ ^ 2) haar1 :=
      hfi2.bdd_mul (c := max ((2 : ℝ) ^ n * hΓ.eigenvalues i) 1) hw_meas
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (scalarStepWeight_pos (hc_pos i) x)]
          exact (scalarStepWeight_bounds _ x).2)
    have hcomm : (fun x : Circle1 =>
        (‖f i x‖ ^ 2 * scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x) * ‖y i‖ ^ 2) =
        fun x => (scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x * ‖f i x‖ ^ 2) * ‖y i‖ ^ 2 := by
      ext x; ring
    rw [hcomm]
    exact hprod.mul_const _
  have hint_Wn_g : Integrable (fun x : Circle1 =>
      (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re) haar1 := by
    -- Finite sum of products `star (g x p) * (W̃(x)^{⊗ n}) p q * g x q`, each `bdd_mul` of `L² * L²`!
    have hWn_meas : ∀ p q : Fin (2 ^ n),
        AEStronglyMeasurable (fun x : Circle1 => matTensorPow (circleTildeW x) n p q) haar1 := by
      intro p q
      have heq : (fun x : Circle1 => matTensorPow (circleTildeW x) n p q) =
          AddCircle.liftIco (1 : ℝ) 0 (fun t =>
            if t < (1 / 4 : ℝ) then matTensorPow (((2 : ℂ)) • P_alt) n p q
            else if t < (1 / 2 : ℝ) then matTensorPow (((2 : ℂ)) • Q_alt) n p q
            else (matTensorPow (1 : Matrix (Fin 2) (Fin 2) ℂ) n) p q) := by
        ext x
        obtain ⟨t, ht', htx, hW⟩ := tildeW_three_branches x
        subst htx
        rw [AddCircle.liftIco_coe_apply ht', hW]
        split_ifs <;> rfl
      rw [heq]
      exact (measurable_liftIco1
        (Measurable.ite measurableSet_Iio measurable_const
          (Measurable.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable
    have hWn_bdd : ∀ p q : Fin (2 ^ n), ∃ B : ℝ, ∀ x : Circle1,
        ‖matTensorPow (circleTildeW x) n p q‖ ≤ B := by
      intro p q
      refine ⟨‖matTensorPow (((2 : ℂ)) • P_alt) n p q‖ +
        ‖matTensorPow (((2 : ℂ)) • Q_alt) n p q‖ +
        ‖(matTensorPow (1 : Matrix (Fin 2) (Fin 2) ℂ) n) p q‖, fun x => ?_⟩
      obtain ⟨t, _, _, hW⟩ := tildeW_three_branches x
      rw [hW]
      split_ifs
      · linarith [norm_nonneg (matTensorPow (((2 : ℂ)) • Q_alt) n p q),
          norm_nonneg ((matTensorPow (1 : Matrix (Fin 2) (Fin 2) ℂ) n) p q)]
      · linarith [norm_nonneg (matTensorPow (((2 : ℂ)) • P_alt) n p q),
          norm_nonneg ((matTensorPow (1 : Matrix (Fin 2) (Fin 2) ℂ) n) p q)]
      · linarith [norm_nonneg (matTensorPow (((2 : ℂ)) • P_alt) n p q),
          norm_nonneg (matTensorPow (((2 : ℂ)) • Q_alt) n p q)]
    have heq : (fun x : Circle1 => (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re) =
        fun x => ∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n),
          (matTensorPow (circleTildeW x) n p q * (star (g x p) * g x q)).re := by
      ext x
      simp only [vecQuad, mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        congr 1; ring
    rw [heq]
    refine integrable_finsetSum Finset.univ fun p _ =>
      integrable_finsetSum Finset.univ fun q _ => ?_
    rcases hWn_bdd p q with ⟨Bpq, hBpq⟩
    have hgpq : Integrable (fun x : Circle1 => star (g x p) * g x q) haar1 := by
      have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hg_an p).memLp_two.toLp _)
        ((hg_an q).memLp_two.toLp _)
      refine h.congr ?_
      filter_upwards [(hg_an p).memLp_two.coeFn_toLp, (hg_an q).memLp_two.coeFn_toLp]
        with x hx1 hx2
      rw [RCLike.inner_apply, hx1, hx2, RCLike.star_def, mul_comm]
    exact (hgpq.bdd_mul (c := Bpq) (hWn_meas p q) (Filter.Eventually.of_forall hBpq)).re
  -- Combine lower bound and upper bound on `∫ (vecQuad (W̃(x)^{⊗ n}) (g x)).re ∂haar1`!
  have hlower : (vecQuad (matTensorPow circleH n) v).re ≤
      ∫ x : Circle1, (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re ∂haar1 := by
    have hlhs_int : Integrable (fun x : Circle1 =>
        (vecQuad (matTensorPow circleH n) v).re +
        2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re) haar1 :=
      (integrable_const _).add hint_cross_sum
    have hae_le : ∀ᵐ x ∂haar1,
        (vecQuad (matTensorPow circleH n) v).re +
        2 * (∑ p : Fin (2 ^ n), star (δ x p) * ψv x p).re ≤
        (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re := by
      filter_upwards [hg₀_ae] with x hx
      rw [← hx]
      exact hpointwise_pyth x
    have hint_le := integral_mono_ae hlhs_int hint_Wn_g hae_le
    rw [integral_add (integrable_const _) hint_cross_sum, integral_const, hint_cross_zero,
      add_zero] at hint_le
    simpa using hint_le
  have hupper : ∫ x : Circle1, (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re ∂haar1 ≤
      (Real.sqrt 2) ^ n * (vecQuad (matPow hΓ (1 / 2)) v).re := by
    have h1 : ∫ x : Circle1, (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re ∂haar1 ≤
        ∑ i : Fin (2 ^ n),
          (∫ x : Circle1, ‖f i x‖ ^ 2 *
            scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x ∂haar1) * ‖y i‖ ^ 2 := by
      calc ∫ x : Circle1, (vecQuad (matTensorPow (circleTildeW x) n) (g x)).re ∂haar1
          ≤ ∫ x : Circle1, (∑ i : Fin (2 ^ n),
              (‖f i x‖ ^ 2 * scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x) *
                ‖y i‖ ^ 2) ∂haar1 :=
            integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun x => (hWn_psd x).2 (g x))
              (integrable_finsetSum Finset.univ fun i _ => hint_step_i i)
              (Filter.Eventually.of_forall hg_step_le)
        _ = ∑ i : Fin (2 ^ n),
              (∫ x : Circle1, ‖f i x‖ ^ 2 *
                scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x ∂haar1) * ‖y i‖ ^ 2 := by
            rw [integral_finsetSum Finset.univ fun i _ => hint_step_i i]
            refine Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    have h2 : ∑ i : Fin (2 ^ n),
          (∫ x : Circle1, ‖f i x‖ ^ 2 *
            scalarStepWeight ((2 : ℝ) ^ n * hΓ.eigenvalues i) x ∂haar1) * ‖y i‖ ^ 2 ≤
        (Real.sqrt 2) ^ n * ∑ i : Fin (2 ^ n), Real.sqrt (hΓ.eigenvalues i) * ‖y i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_right (hf_int_le i) (sq_nonneg ‖y i‖)
      have hsq2 : Real.sqrt ((2 : ℝ) ^ n * hΓ.eigenvalues i) =
          (Real.sqrt 2) ^ n * Real.sqrt (hΓ.eigenvalues i) := by
        have hsqrt2_pow : ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
        rw [Real.sqrt_mul (by positivity), hsqrt2_pow n]
      rwa [hsq2, mul_assoc] at hi
    have hquad_sqrt : (vecQuad (matPow hΓ (1 / 2)) v).re =
        ∑ i : Fin (2 ^ n), Real.sqrt (hΓ.eigenvalues i) * ‖y i‖ ^ 2 := by
      unfold matPow matCFC vecQuad
      have hmul : (U * Matrix.diagonal (fun i => (((hΓ.eigenvalues i ^ (1 / 2 : ℝ) : ℝ)) : ℂ)) * Uᴴ) *ᵥ v =
          U *ᵥ (Matrix.diagonal (fun i => (((hΓ.eigenvalues i ^ (1 / 2 : ℝ) : ℝ)) : ℂ)) *ᵥ y) := by
        simp [y, mulVec_mulVec, Matrix.mul_assoc]
      change (star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (((hΓ.eigenvalues i ^ (1 / 2 : ℝ) : ℝ)) : ℂ)) * Uᴴ) *ᵥ v)).re = _
      rw [hmul, dotProduct_mulVec]
      have hstar : star v ᵥ* U = star y := by
        ext i; simp [y, vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
      rw [hstar]
      simp only [dotProduct, Complex.re_sum, mulVec, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm])
        (fun hi => False.elim (hi (Finset.mem_univ i)))]
      simp only [↓reduceIte, Pi.star_apply, ← Real.sqrt_eq_rpow]
      have hnorm_re : (star (y i) * y i).re = ‖y i‖ ^ 2 := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have e : star (y i) * (((Real.sqrt (hΓ.eigenvalues i) : ℝ) : ℂ) * y i) =
          ((Real.sqrt (hΓ.eigenvalues i) : ℝ) : ℂ) * (star (y i) * y i) := by ring
      rw [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_re]
    rw [hquad_sqrt]
    exact le_trans h1 h2
  have hcomb : (vecQuad (matTensorPow circleH n) v).re ≤
      (Real.sqrt 2) ^ n * (vecQuad (matPow hΓ (1 / 2)) v).re :=
    le_trans hlower hupper
  -- Divide by `(Real.sqrt 2) ^ n > 0`!
  have hscale : (vecQuad (matTensorPow circleM n) v).re =
      ((1 / Real.sqrt 2 : ℝ) ^ n) * (vecQuad (matTensorPow circleH n) v).re := by
    unfold circleM
    rw [matTensorPow_smul]
    have hpow : ((((1 / Real.sqrt 2 : ℝ)) : ℂ) ^ n) =
        ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ)) : ℂ) := by push_cast; rfl
    rw [hpow]
    have him := vecQuad_im_zero_of_hermitian (isPD_matTensorPow isPD_circleH n).1 v
    unfold vecQuad at him ⊢
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  rw [hscale]
  have hcancel : ((1 / Real.sqrt 2 : ℝ) ^ n) *
      ((Real.sqrt 2) ^ n * (vecQuad (matPow hΓ (1 / 2)) v).re) =
      (vecQuad (matPow hΓ (1 / 2)) v).re := by
    rw [← mul_assoc, ← mul_pow]
    have hs2 : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 :=
      one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two))
    rw [hs2, one_pow, one_mul]
  rw [← hcancel]
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-! ## 4. Explicit Rational Completing-the-Square Certificate `H_cts ≼ₗ circleH` (`M_cts ≼ₗ circleM`) -/

/-- Explicit rational positive-definite completing-the-square lower bound for `circleH`:
    `H_cts = (3798117 / 3800000) I_2 + (1 / 80) X + (1 / 80) Z - (467 / 1900000) Y`. -/
def H_cts : Matrix (Fin 2) (Fin 2) ℂ :=
  ((3798117 / 3800000 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
  ((1 / 80 : ℂ)) • pauliX +
  ((1 / 80 : ℂ)) • pauliZ -
  ((467 / 1900000 : ℂ)) • pauliY

/-- Scaled explicit algebraic-entry lower bound `M_cts = 2^{-1/2} H_cts ≼ₗ circleM`! -/
def M_cts : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 2 : ℝ)) : ℂ) • H_cts

lemma isPD_H_cts : IsPD H_cts := by
  have hH : H_cts.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_cts, pauliX, pauliY, pauliZ, mat2, conjTranspose_apply]; ring
  refine isPD_of_strictDiagDom hH (δ := (9 / 10 : ℝ)) (by norm_num) fun i => ?_
  fin_cases i
  · change (9 / 10 : ℝ) + ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖H_cts 0 j‖ ≤ (H_cts 0 0).re
    have herase : (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
    rw [herase, Finset.sum_singleton]
    have h00 : (H_cts 0 0).re = (3798117 / 3800000 : ℝ) + (1 / 80 : ℝ) := by
      simp [H_cts, pauliX, pauliY, pauliZ, mat2]
    have h01 : H_cts 0 1 = (1 / 80 : ℂ) + (467 / 1900000 : ℂ) * Complex.I := by
      simp [H_cts, pauliX, pauliY, pauliZ, mat2]
    have hnorm01 : ‖H_cts 0 1‖ ≤ (1 / 80 : ℝ) + (467 / 1900000 : ℝ) := by
      rw [h01]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    rw [h00]
    linarith
  · change (9 / 10 : ℝ) + ∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖H_cts 1 j‖ ≤ (H_cts 1 1).re
    have herase : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
    rw [herase, Finset.sum_singleton]
    have h11 : (H_cts 1 1).re = (3798117 / 3800000 : ℝ) - (1 / 80 : ℝ) := by
      simp [H_cts, pauliX, pauliY, pauliZ, mat2]; norm_num
    have h10 : H_cts 1 0 = (1 / 80 : ℂ) - (467 / 1900000 : ℂ) * Complex.I := by
      simp [H_cts, pauliX, pauliY, pauliZ, mat2]
    have hnorm10 : ‖H_cts 1 0‖ ≤ (1 / 80 : ℝ) + (467 / 1900000 : ℝ) := by
      rw [h10]
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    rw [h11]
    linarith

lemma isPD_M_cts : IsPD M_cts := by
  unfold M_cts
  have hc : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  refine ⟨isHermitian_real_smul (1 / Real.sqrt 2) isPD_H_cts.1, fun v hv => ?_⟩
  have hq : vecQuad ((((1 / Real.sqrt 2 : ℝ)) : ℂ) • H_cts) v =
      (((1 / Real.sqrt 2 : ℝ)) : ℂ) * vecQuad H_cts v := by
    simp [vecQuad, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hq]
  have him : (vecQuad H_cts v).im = 0 := vecQuad_im_zero_of_hermitian isPD_H_cts.1 v
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  exact mul_pos hc (isPD_H_cts.2 v hv)

/-! ### Fourier Coefficients of `chiQuarter1`, `chiQuarter2`, and 6-Pair Catalan Enclosure -/

private lemma integral_chiQuarter1 :
    ∫ x : Circle1, chiQuarter1 x ∂haar1 = (1 / 4 : ℝ) ∧
    ∫ x : Circle1, ‖((chiQuarter1 x : ℝ) : ℂ)‖ ^ 2 ∂haar1 = (1 / 4 : ℝ) := by
  have hsq : (fun x : Circle1 => ‖((chiQuarter1 x : ℝ) : ℂ)‖ ^ 2) = chiQuarter1 := by
    ext x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    unfold chiQuarter1
    rw [AddCircle.liftIco_coe_apply ht']
    split_ifs <;> simp
  rw [hsq, and_self]
  unfold chiQuarter1
  rw [integral_haar1_liftIco]
  let g : ℝ → ℝ := fun t => if t < (1 / 4 : ℝ) then 1 else 0
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 4 : ℝ) := by rw [ae_iff]; simp
  have hae_left : (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume.restrict (Set.uIoc 0 (1 / 4))] g := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hlt : t < (1 / 4 : ℝ) := lt_of_le_of_ne hmem.2 ht
    dsimp only [g]; simp only [hlt, ↓reduceIte]
  have hae_right : (fun _ : ℝ => (0 : ℝ)) =ᵐ[volume.restrict (Set.uIoc (1 / 4) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hnot : ¬ (t < (1 / 4 : ℝ)) := not_lt.mpr (le_of_lt hmem.1)
    dsimp only [g]; simp only [hnot, ↓reduceIte]
  have hint_left : IntervalIntegrable g volume 0 (1 / 4) :=
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1 / 4) (c := (1 : ℝ))).congr_ae hae_left
  have hint_right : IntervalIntegrable g volume (1 / 4) 1 :=
    (intervalIntegrable_const (μ := volume) (a := (1 / 4 : ℝ)) (b := 1) (c := (0 : ℝ))).congr_ae hae_right
  change ∫ a in (0 : ℝ)..1, g a = 1 / 4
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hval_left : ∫ a in (0 : ℝ)..(1 / 4), g a = 1 / 4 := by
    rw [← intervalIntegral.integral_congr_ae_restrict hae_left]
    simp
  have hval_right : ∫ a in (1 / 4 : ℝ)..1, g a = 0 := by
    rw [← intervalIntegral.integral_congr_ae_restrict hae_right]
    simp
  rw [hval_left, hval_right, add_zero]

private lemma chiQuarter2_shift (x : Circle1) :
    chiQuarter2 (x + (((1 / 4 : ℝ)) : Circle1)) = chiQuarter1 x := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
  unfold chiQuarter1 chiQuarter2
  rw [AddCircle.liftIco_coe_apply ht']
  by_cases h1 : t < (1 / 4 : ℝ)
  · have hmem : (t + 1 / 4) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [ht'.1], by linarith⟩
    have hcoe : (t : Circle1) + (((1 / 4 : ℝ)) : Circle1) = (((t + 1 / 4 : ℝ)) : Circle1) :=
      (QuotientAddGroup.mk_add _ t (1 / 4)).symm
    rw [hcoe, AddCircle.liftIco_coe_apply hmem]
    have hand : (1 / 4 : ℝ) ≤ t + 1 / 4 ∧ t + 1 / 4 < (1 / 2 : ℝ) := ⟨by linarith [ht'.1], by linarith⟩
    simp only [hand, h1, and_self, ↓reduceIte]
  · by_cases h2 : t < (3 / 4 : ℝ)
    · have hmem : (t + 1 / 4) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [ht'.1], by linarith⟩
      have hcoe : (t : Circle1) + (((1 / 4 : ℝ)) : Circle1) = (((t + 1 / 4 : ℝ)) : Circle1) :=
        (QuotientAddGroup.mk_add _ t (1 / 4)).symm
      rw [hcoe, AddCircle.liftIco_coe_apply hmem]
      have hnot : ¬ ((1 / 4 : ℝ) ≤ t + 1 / 4 ∧ t + 1 / 4 < (1 / 2 : ℝ)) := by
        intro h; linarith
      simp only [hnot, h1, ↓reduceIte]
    · have hmem : (t - 3 / 4) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨by linarith, by linarith [ht'.2]⟩
      have hcoe : (t : Circle1) + (((1 / 4 : ℝ)) : Circle1) = (((t - 3 / 4 : ℝ)) : Circle1) := by
        rw [← QuotientAddGroup.mk_add _ t (1 / 4)]
        have hper : t + 1 / 4 = (t - 3 / 4) + (1 : ℝ) := by ring
        rw [hper, AddCircle.coe_add_period (1 : ℝ) (t - 3 / 4)]
      rw [hcoe, AddCircle.liftIco_coe_apply hmem]
      have hnot : ¬ ((1 / 4 : ℝ) ≤ t - 3 / 4 ∧ t - 3 / 4 < (1 / 2 : ℝ)) := by
        intro h; linarith [ht'.2]
      simp only [hnot, h1, ↓reduceIte]

private lemma integral_chiQuarter2 :
    ∫ x : Circle1, chiQuarter2 x ∂haar1 = (1 / 4 : ℝ) := by
  rw [← integral_add_right_eq_self (μ := haar1) chiQuarter2 (((1 / 4 : ℝ)) : Circle1)]
  simp_rw [chiQuarter2_shift]
  exact integral_chiQuarter1.1

private lemma fourierCoeff_chiQuarter2_eq (n : ℤ) :
    fourierCoeff (fun x => ((chiQuarter2 x : ℝ) : ℂ)) n =
      fourier (-n) (((1 / 4 : ℝ)) : Circle1) *
        fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ)) n := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := haar1)
    (fun x : Circle1 => fourier (-n) x * ((chiQuarter2 x : ℝ) : ℂ)) (((1 / 4 : ℝ)) : Circle1)]
  simp_rw [chiQuarter2_shift, fourier_map_add]
  have hrew : (fun x : Circle1 =>
      (fourier (-n) x * fourier (-n) (((1 / 4 : ℝ)) : Circle1)) * ((chiQuarter1 x : ℝ) : ℂ)) =
      fun x => fourier (-n) (((1 / 4 : ℝ)) : Circle1) *
        (fourier (-n) x * ((chiQuarter1 x : ℝ) : ℂ)) := by
    ext x; ring
  rw [hrew, integral_const_mul]

private lemma fourier_neg_nat_quarter (m : ℕ) :
    fourier (-(m : ℤ)) (((1 / 4 : ℝ)) : Circle1) = (-Complex.I) ^ m := by
  have h1 : fourier (-1 : ℤ) (((1 / 4 : ℝ)) : Circle1) = -Complex.I := by
    rw [fourier_coe_apply]
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (((1 / 4 : ℝ)) : ℂ) / ((1 : ℝ) : ℂ) =
        (((-(Real.pi / 2) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  induction m with
  | zero => simp
  | succ k ih =>
    have hcast : (-(((k + 1 : ℕ)) : ℤ)) = (-(k : ℤ)) + (-1 : ℤ) := by push_cast; ring
    rw [hcast, fourier_add, ih, h1, pow_succ]

private lemma fourierCoeff_chiQuarter1_nonzero {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ)) n =
      ((1 : ℂ) / (-2 * ↑Real.pi * Complex.I * (n : ℂ))) *
        (fourier (-n) (((1 / 4 : ℝ)) : Circle1) - 1) := by
  let g : ℝ → ℂ := fun t => fourier (-n) (t : Circle1) * (if t < (1 / 4 : ℝ) then (1 : ℂ) else 0)
  have hlift : (fun x : Circle1 => fourier (-n) x * ((chiQuarter1 x : ℝ) : ℂ)) =
      AddCircle.liftIco (1 : ℝ) 0 g := by
    ext x
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    unfold chiQuarter1 g
    rw [AddCircle.liftIco_coe_apply ht', AddCircle.liftIco_coe_apply ht']
    split_ifs <;> simp
  have hfc_eq : fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ)) n =
      ∫ t in (0 : ℝ)..1, g t := by
    simp only [fourierCoeff, smul_eq_mul]
    change (∫ x : Circle1, fourier (-n) x * ((chiQuarter1 x : ℝ) : ℂ) ∂haar1) = _
    rw [hlift, integral_haar1_liftIco]
  rw [hfc_eq]
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 / 4 : ℝ) := by rw [ae_iff]; simp
  have hae_left : (fun t : ℝ => fourier (-n) (t : Circle1)) =ᵐ[volume.restrict (Set.uIoc 0 (1 / 4))] g := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hlt : t < (1 / 4 : ℝ) := lt_of_le_of_ne hmem.2 ht
    dsimp only [g]; simp only [hlt, ↓reduceIte, mul_one]
  have hae_right : (fun _ : ℝ => (0 : ℂ)) =ᵐ[volume.restrict (Set.uIoc (1 / 4) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have hnot : ¬ (t < (1 / 4 : ℝ)) := not_lt.mpr (le_of_lt hmem.1)
    dsimp only [g]; simp only [hnot, ↓reduceIte, mul_zero]
  have hf_cont : Continuous (fun t : ℝ => fourier (-n) (t : Circle1)) :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hint_left : IntervalIntegrable g volume 0 (1 / 4) :=
    (hf_cont.intervalIntegrable 0 (1 / 4)).congr_ae hae_left
  have hint_right : IntervalIntegrable g volume (1 / 4) 1 :=
    (intervalIntegrable_const (μ := volume) (a := (1 / 4 : ℝ)) (b := 1) (c := (0 : ℂ))).congr_ae hae_right
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    ← intervalIntegral.integral_congr_ae_restrict hae_left,
    ← intervalIntegral.integral_congr_ae_restrict hae_right]
  simp only [intervalIntegral.integral_zero, add_zero]
  let F : ℝ → ℂ := fun y =>
    (((1 : ℝ)) : ℂ) / (-2 * ↑Real.pi * Complex.I * (n : ℂ)) * fourier (-n) (y : Circle1)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 4),
      HasDerivAt F (fourier (-n) (y : Circle1)) y :=
    fun y _ => has_antideriv_at_fourier_neg instFactZeroLtOne hn y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 (1 / 4))]
  simp only [F, Complex.ofReal_one, QuotientAddGroup.mk_zero, fourier_eval_zero]
  ring

private lemma tsum_int_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℤ → E} (hg : Summable g) :
    (∑' n : ℤ, g n) = g 0 + (∑' m : ℕ, g ((m + 1 : ℕ) : ℤ)) +
      (∑' m : ℕ, g (-((m + 1 : ℕ) : ℤ))) := by
  rw [tsum_int_eq_zero_add_tsum_pnat hg,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => g (n : ℤ)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => g (-(n : ℤ)))]

private lemma tsum_chiQuarter_pos_sq :
    Summable (fun m : ℕ =>
      ‖fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ)) ((m + 1 : ℕ) : ℤ)‖ ^ 2) ∧
    (∑' m : ℕ,
      ‖fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ)) ((m + 1 : ℕ) : ℤ)‖ ^ 2) = (3 / 32 : ℝ) ∧
    (∑' m : ℕ,
      ‖fourierCoeff (fun x => ((chiQuarter2 x : ℝ) : ℂ)) ((m + 1 : ℕ) : ℤ)‖ ^ 2) = (3 / 32 : ℝ) := by
  let χ1 : Circle1 → ℂ := fun x => ((chiQuarter1 x : ℝ) : ℂ)
  have hχ1_bdd : ∀ x : Circle1, ‖χ1 x‖ ≤ 1 := fun x => by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    simp only [χ1, chiQuarter1, AddCircle.liftIco_coe_apply ht']
    split_ifs <;> simp
  have hχ1_mem : MemLp χ1 2 haar1 :=
    MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp measurable_chiQuarter1).aestronglyMeasurable
      1 (Filter.Eventually.of_forall hχ1_bdd)
  have hparseval := @hasSum_sq_fourierCoeff (1 : ℝ) instFactZeroLtOne (hχ1_mem.toLp χ1)
  have hcoe_fc : ∀ n : ℤ, fourierCoeff ((hχ1_mem.toLp χ1) : Circle1 → ℂ) n = fourierCoeff χ1 n :=
    fun n => congrFun (fourierCoeff_congr_ae hχ1_mem.coeFn_toLp) n
  have hint_eq : ∫ t : Circle1, ‖((hχ1_mem.toLp χ1) : Circle1 → ℂ) t‖ ^ 2 ∂haar1 = (1 / 4 : ℝ) := by
    have hae : (fun t : Circle1 => ‖((hχ1_mem.toLp χ1) : Circle1 → ℂ) t‖ ^ 2) =ᵐ[haar1]
        fun t => ‖χ1 t‖ ^ 2 := by
      filter_upwards [hχ1_mem.coeFn_toLp] with t ht; rw [ht]
    rw [integral_congr_ae hae]
    exact integral_chiQuarter1.2
  simp_rw [hcoe_fc] at hparseval
  rw [hint_eq] at hparseval
  have hsum_int : Summable (fun n : ℤ => ‖fourierCoeff χ1 n‖ ^ 2) := hparseval.summable
  have hsum_pos : Summable (fun m : ℕ => ‖fourierCoeff χ1 ((m + 1 : ℕ) : ℤ)‖ ^ 2) :=
    hsum_int.comp_injective (fun a b hab => by omega)
  have hsplit := tsum_int_split hsum_int
  rw [hparseval.tsum_eq] at hsplit
  have hc0 : ‖fourierCoeff χ1 0‖ ^ 2 = (1 / 16 : ℝ) := by
    have h0 : fourierCoeff χ1 0 = (((1 / 4 : ℝ)) : ℂ) := by
      have hχ1_real_int : Integrable chiQuarter1 haar1 := by
        simpa [χ1] using (hχ1_mem.integrable one_le_two).re
      simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, χ1]
      simpa using (Complex.ofRealCLM.integral_comp_comm hχ1_real_int).trans
        (congrArg Complex.ofReal integral_chiQuarter1.1)
    rw [h0]; norm_num
  have hsymm : ∀ m : ℕ,
      ‖fourierCoeff χ1 (-((m + 1 : ℕ) : ℤ))‖ ^ 2 = ‖fourierCoeff χ1 ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
    intro m
    have hreal : (fun x : Circle1 => star (χ1 x)) = χ1 := by
      ext x; simp [χ1]
    have hst := fourierCoeff_star χ1 (-((m + 1 : ℕ) : ℤ))
    rw [hreal, neg_neg] at hst
    rw [hst, norm_star]
  simp_rw [hsymm] at hsplit
  rw [hc0] at hsplit
  have hval1 : (∑' m : ℕ, ‖fourierCoeff χ1 ((m + 1 : ℕ) : ℤ)‖ ^ 2) = (3 / 32 : ℝ) := by linarith
  have hnorm2 : ∀ m : ℕ,
      ‖fourierCoeff (fun x => ((chiQuarter2 x : ℝ) : ℂ)) ((m + 1 : ℕ) : ℤ)‖ ^ 2 =
      ‖fourierCoeff χ1 ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
    intro m
    rw [fourierCoeff_chiQuarter2_eq, norm_mul]
    have hfn : ‖fourier (-((m + 1 : ℕ) : ℤ)) (((1 / 4 : ℝ)) : Circle1)‖ = 1 := by
      rw [fourier_apply, Circle.norm_coe]
    rw [hfn, one_mul]
  refine ⟨hsum_pos, hval1, ?_⟩
  simp_rw [hnorm2]
  exact hval1

/-- Positive-frequency cross-series `c_Y = (1 / π²) ∑_{m=0}^∞ (-1)^m / (2m+1)²` satisfies
    `926 / 10000 < c_Y < 942 / 10000` (via 6 alternating pairs + telescoping tail `1 / 625`)! -/
private lemma catalan_cross_series_bounds :
    let q4 : Circle1 := (((1 / 4 : ℝ)) : Circle1)
    let c1 : ℤ → ℂ := fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ))
    let cross : ℕ → ℝ := fun m =>
      (Complex.I * (fourier (-((m + 1 : ℕ) : ℤ)) q4 -
        star (fourier (-((m + 1 : ℕ) : ℤ)) q4))).re * ‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2
    Summable cross ∧
    (926 / 10000 : ℝ) < (∑' m : ℕ, cross m) ∧
    (∑' m : ℕ, cross m) < (942 / 10000 : ℝ) := by
  intro q4 c1 cross
  have hsum_c1 := tsum_chiQuarter_pos_sq.1
  have hcross_abs : ∀ m : ℕ, |cross m| ≤ 2 * ‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
    intro m
    unfold cross
    have hsq_abs : |‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2| = ‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, hsq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc |(Complex.I * (fourier (-((m + 1 : ℕ) : ℤ)) q4 -
            star (fourier (-((m + 1 : ℕ) : ℤ)) q4))).re|
        ≤ ‖Complex.I * (fourier (-((m + 1 : ℕ) : ℤ)) q4 -
            star (fourier (-((m + 1 : ℕ) : ℤ)) q4))‖ := Complex.abs_re_le_norm _
      _ ≤ 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          refine le_trans (norm_sub_le _ _) ?_
          rw [norm_star, fourier_apply, Circle.norm_coe]
          norm_num
  have hsum_cross : Summable cross :=
    Summable.of_norm_bounded (hsum_c1.mul_left 2) fun m => by
      rw [Real.norm_eq_abs]; exact hcross_abs m
  -- Evaluate `cross` on the 4 residue classes `4 * k + r` (`r ∈ Fin 4`)!
  have hpow4 : ∀ k : ℕ, (-Complex.I) ^ (4 * k) = 1 := by
    intro k
    rw [pow_mul]
    have h4 : (-Complex.I) ^ 4 = (1 : ℂ) := by
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = 1 := by simp [Complex.I_sq]
    rw [h4, one_pow]
  have hnorm_c1_odd : ∀ n : ℕ, (-Complex.I) ^ n = -Complex.I ∨ (-Complex.I) ^ n = Complex.I →
      n ≠ 0 → ‖c1 (n : ℤ)‖ ^ 2 = 1 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2) := by
    intro n hpow hne
    have hnz : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    have hc1 := fourierCoeff_chiQuarter1_nonzero hnz
    change c1 (n : ℤ) = _ at hc1
    rw [fourier_neg_nat_quarter n] at hc1
    rw [hc1, norm_mul, mul_pow, norm_div, div_pow, norm_one, one_pow]
    have hden : ‖(-2 : ℂ) * ↑Real.pi * Complex.I * ((n : ℤ) : ℂ)‖ ^ 2 =
        4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
      have : (-2 : ℂ) * ↑Real.pi * Complex.I * ((n : ℤ) : ℂ) =
          (((-2 * Real.pi * (n : ℝ) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hnum : ‖(-Complex.I) ^ n - 1‖ ^ 2 = 2 := by
      rcases hpow with h1 | h2
      · rw [h1, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      · rw [h2, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
    rw [hden, hnum]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    field_simp [hpi_ne, hn_ne]
    ring
  have hblock0 : ∀ k : ℕ,
      cross (4 * k) = (1 / Real.pi ^ 2) * (1 / (4 * (k : ℝ) + 1) ^ 2) := by
    intro k
    unfold cross
    rw [fourier_neg_nat_quarter (4 * k + 1)]
    have hp : (-Complex.I) ^ (4 * k + 1) = -Complex.I := by
      rw [pow_succ, hpow4 k, one_mul]
    have hn1 := hnorm_c1_odd (4 * k + 1) (Or.inl hp) (by omega)
    rw [hp, hn1]
    have hre : (Complex.I * (-Complex.I - star (-Complex.I))).re = 2 := by
      simp; norm_num
    rw [hre]
    push_cast
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_ne : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpi_ne, hk_ne]
  have hblock1 : ∀ k : ℕ, cross (4 * k + 1) = 0 := by
    intro k
    unfold cross
    have h42 : 4 * k + 1 + 1 = 4 * k + 2 := by omega
    rw [h42, fourier_neg_nat_quarter (4 * k + 2)]
    have hp : (-Complex.I) ^ (4 * k + 2) = -1 := by
      calc (-Complex.I) ^ (4 * k + 2) = (-Complex.I) ^ (4 * k) * (-Complex.I) ^ 2 := by ring
        _ = -1 := by rw [hpow4 k]; simp [Complex.I_sq]
    rw [hp]
    simp
  have hblock2 : ∀ k : ℕ,
      cross (4 * k + 2) = -(1 / Real.pi ^ 2) * (1 / (4 * (k : ℝ) + 3) ^ 2) := by
    intro k
    unfold cross
    have h43 : 4 * k + 2 + 1 = 4 * k + 3 := by omega
    rw [h43, fourier_neg_nat_quarter (4 * k + 3)]
    have hp : (-Complex.I) ^ (4 * k + 3) = Complex.I := by
      calc (-Complex.I) ^ (4 * k + 3) = (-Complex.I) ^ (4 * k) * (-Complex.I) ^ 2 * (-Complex.I) := by ring
        _ = Complex.I := by rw [hpow4 k]; simp [Complex.I_sq]
    have hn3 := hnorm_c1_odd (4 * k + 3) (Or.inr hp) (by omega)
    rw [hp, hn3]
    have hre : (Complex.I * (Complex.I - star Complex.I)).re = -2 := by
      simp; norm_num
    rw [hre]
    push_cast
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_ne : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hpi_ne, hk_ne]
  have hblock3 : ∀ k : ℕ, cross (4 * k + 3) = 0 := by
    intro k
    unfold cross
    have h44 : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
    rw [h44, fourier_neg_nat_quarter (4 * (k + 1)), hpow4 (k + 1)]
    simp
  -- Group `∑' m : ℕ, cross m` into blocks of 4 via explicit `ℕ × Fin 4 ≃ ℕ`!
  let e4 : ℕ × Fin 4 ≃ ℕ :=
    { toFun := fun p => 4 * p.1 + p.2.1
      invFun := fun m => (m / 4, ⟨m % 4, Nat.mod_lt m (by decide)⟩)
      left_inv := fun ⟨k, ⟨r, hr⟩⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun m => by
        dsimp; omega }
  let pairTerm : ℕ → ℝ := fun k =>
    1 / (4 * (k : ℝ) + 1) ^ 2 - 1 / (4 * (k : ℝ) + 3) ^ 2
  have htsum_eq : (∑' m : ℕ, cross m) = (1 / Real.pi ^ 2) * (∑' k : ℕ, pairTerm k) := by
    rw [← e4.tsum_eq]
    have hsum_prod : Summable (cross ∘ e4) := hsum_cross.comp_injective e4.injective
    change (∑' p : ℕ × Fin 4, (cross ∘ e4) p) = _
    rw [hsum_prod.tsum_prod' (fun k => (hasSum_fintype _).summable)]
    have hinner : ∀ k : ℕ, (∑' r : Fin 4, (cross ∘ e4) (k, r)) =
        (1 / Real.pi ^ 2) * pairTerm k := by
      intro k
      rw [tsum_fintype, Fin.sum_univ_four]
      change cross (4 * k + 0) + cross (4 * k + 1) + cross (4 * k + 2) + cross (4 * k + 3) = _
      rw [Nat.add_zero, hblock0 k, hblock1 k, hblock2 k, hblock3 k]
      unfold pairTerm
      ring
    simp_rw [hinner, tsum_mul_left]
  -- Telescoping bounds on `∑' k : ℕ, pairTerm k`:
  have hpair_nn : ∀ k : ℕ, 0 ≤ pairTerm k := by
    intro k
    unfold pairTerm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle : (4 * (k : ℝ) + 1) ^ 2 ≤ (4 * (k : ℝ) + 3) ^ 2 := by nlinarith
    have hpos : 0 < (4 * (k : ℝ) + 1) ^ 2 := by positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  have hpair_tel : ∀ k : ℕ,
      pairTerm k ≤ 1 / (4 * (k : ℝ) + 1) ^ 2 - 1 / (4 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    intro k
    unfold pairTerm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle : (4 * (k : ℝ) + 3) ^ 2 ≤ (4 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith
    have hpos : 0 < (4 * (k : ℝ) + 3) ^ 2 := by positivity
    linarith [one_div_le_one_div_of_le hpos hle]
  have hsum_pair : Summable pairTerm := by
    refine summable_of_sum_range_le hpair_nn (c := 1) fun N => ?_
    calc ∑ k ∈ Finset.range N, pairTerm k
        ≤ ∑ k ∈ Finset.range N,
            (1 / (4 * (k : ℝ) + 1) ^ 2 - 1 / (4 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ => hpair_tel k
      _ = 1 / (4 * ((0 : ℕ) : ℝ) + 1) ^ 2 - 1 / (4 * (N : ℝ) + 1) ^ 2 :=
          Finset.sum_range_sub' (fun k : ℕ => 1 / (4 * (k : ℝ) + 1) ^ 2) N
      _ ≤ 1 := by
          have hnn : 0 ≤ 1 / (4 * (N : ℝ) + 1) ^ 2 := by positivity
          norm_num at *; linarith
  -- Split off first 6 pairs (`Finset.range 6`)!
  have hsplit6 : (∑' k : ℕ, pairTerm k) =
      (∑ k ∈ Finset.range 6, pairTerm k) + (∑' j : ℕ, pairTerm (j + 6)) :=
    (hsum_pair.sum_add_tsum_nat_add 6).symm
  have htail_nn : 0 ≤ ∑' j : ℕ, pairTerm (j + 6) :=
    tsum_nonneg fun j => hpair_nn (j + 6)
  have htail_le : (∑' j : ℕ, pairTerm (j + 6)) ≤ (1 / 625 : ℝ) := by
    have hsum_shift : Summable (fun j : ℕ => pairTerm (j + 6)) :=
      hsum_pair.comp_injective (fun a b hab => by omega)
    refine hsum_shift.tsum_le_of_sum_range_le fun N => ?_
    calc ∑ j ∈ Finset.range N, pairTerm (j + 6)
        ≤ ∑ j ∈ Finset.range N,
            (1 / (4 * ((j + 6 : ℕ) : ℝ) + 1) ^ 2 -
              1 / (4 * ((j + 1 + 6 : ℕ) : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := hpair_tel (j + 6)
          have heq : j + 6 + 1 = j + 1 + 6 := by omega
          rwa [heq] at h
      _ = 1 / (4 * ((0 + 6 : ℕ) : ℝ) + 1) ^ 2 -
          1 / (4 * ((N + 6 : ℕ) : ℝ) + 1) ^ 2 :=
          Finset.sum_range_sub' (fun j : ℕ => 1 / (4 * ((j + 6 : ℕ) : ℝ) + 1) ^ 2) N
      _ ≤ 1 / 625 := by
          have hnn : 0 ≤ 1 / (4 * ((N + 6 : ℕ) : ℝ) + 1) ^ 2 := by positivity
          have hfirst : (1 : ℝ) / (4 * ((0 + 6 : ℕ) : ℝ) + 1) ^ 2 = 1 / 625 := by norm_num
          linarith
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by
    have h := Real.pi_lt_d20
    linarith
  have hpi2_gt : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_lt : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  let S6 : ℝ := ∑ k ∈ Finset.range 6, pairTerm k
  have hS6_gt : (9151 / 10000 : ℝ) < S6 := by
    simp only [S6, pairTerm, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hS6_lt : S6 < (9152 / 10000 : ℝ) := by
    simp only [S6, pairTerm, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  refine ⟨hsum_cross, ?_, ?_⟩
  · rw [htsum_eq, hsplit6]
    have hnum_gt : (9151 / 10000 : ℝ) < S6 + ∑' j : ℕ, pairTerm (j + 6) := by linarith
    have hdiv1 : (9151 / 10000 : ℝ) / (31416 / 10000 : ℝ) ^ 2 <
        (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 := by
      have h1 : (9151 / 10000 : ℝ) / (31416 / 10000 : ℝ) ^ 2 <
          (9151 / 10000 : ℝ) / Real.pi ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_lt
      have h2 : (9151 / 10000 : ℝ) / Real.pi ^ 2 <
          (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 :=
        div_lt_div_of_pos_right hnum_gt (by positivity)
      exact lt_trans h1 h2
    have hrat_lo : (926 / 10000 : ℝ) < (9151 / 10000 : ℝ) / (31416 / 10000 : ℝ) ^ 2 := by norm_num
    have hrew : (1 / Real.pi ^ 2) * (S6 + ∑' j : ℕ, pairTerm (j + 6)) =
        (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 := by ring
    rw [hrew]
    exact lt_trans hrat_lo hdiv1
  · rw [htsum_eq, hsplit6]
    have hnum_lt : S6 + (∑' j : ℕ, pairTerm (j + 6)) < (9152 / 10000 : ℝ) + (1 / 625 : ℝ) := by
      linarith
    have hdiv2 : (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 <
        ((9152 / 10000 : ℝ) + (1 / 625 : ℝ)) / (31415 / 10000 : ℝ) ^ 2 := by
      have h1 : (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 <
          ((9152 / 10000 : ℝ) + (1 / 625 : ℝ)) / Real.pi ^ 2 :=
        div_lt_div_of_pos_right hnum_lt (by positivity)
      have h2 : ((9152 / 10000 : ℝ) + (1 / 625 : ℝ)) / Real.pi ^ 2 <
          ((9152 / 10000 : ℝ) + (1 / 625 : ℝ)) / (31415 / 10000 : ℝ) ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_gt
      exact lt_trans h1 h2
    have hrat_hi : ((9152 / 10000 : ℝ) + (1 / 625 : ℝ)) / (31415 / 10000 : ℝ) ^ 2 <
        (942 / 10000 : ℝ) := by norm_num
    have hrew : (1 / Real.pi ^ 2) * (S6 + ∑' j : ℕ, pairTerm (j + 6)) =
        (S6 + ∑' j : ℕ, pairTerm (j + 6)) / Real.pi ^ 2 := by ring
    rw [hrew]
    exact lt_trans hdiv2 hrat_hi

/-- **Completing-the-Square Matrix Lower Bound Theorem**:
    `H_cts ≼ₗ circleH` unconditionally on `ℂ²`! -/
theorem H_cts_le_circleH : H_cts ≼ₗ circleH := by
  refine ⟨isPD_circleH.1.sub isPD_H_cts.1, fun u => ?_⟩
  rw [vecQuad_sub, Complex.sub_re, sub_nonneg]
  rcases vecQuad_circleH_eq_norm_sq u with ⟨hu, hhu_mem, _, hre_H⟩
  rw [hre_H]
  let f : H2Circle := -hu
  have hf_mem : f ∈ posFreqSubmodule2 := posFreqSubmodule2.neg_mem hhu_mem
  have hdiff_eq : constH2 u - hu = constH2 u + f := by simp [f, sub_eq_add_neg]
  rw [hdiff_eq]
  -- Express `‖opMS (constH2 u + f)‖²` as `∫ (vecQuad (circleTildeW x) (u + f(x))).re ∂haar1`:
  let uf : H2Circle := constH2 u + f
  have hnorm_uf : ‖opMS uf‖ ^ 2 =
      ∫ x : Circle1,
        (vecQuad (circleTildeW x) (fun i => u i + (f i : Circle1 → ℂ) x)).re ∂haar1 := by
    have h1 : (⟪opMS uf, opMS uf⟫).re = ‖opMS uf‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h1, inner_opMS_eq_integral_tildeW]
    have hint_c : Integrable (fun x : Circle1 =>
        ∑ j : Fin 2, star ((uf j : Circle1 → ℂ) x) *
          (∑ k : Fin 2, circleTildeW x j k * (uf k : Circle1 → ℂ) x)) haar1 := by
      have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS uf 0) (opMS uf 0)).add
        (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS uf 1) (opMS uf 1))
      refine h.congr ?_
      filter_upwards [opMS_apply_coeFn uf 0, opMS_apply_coeFn uf 1] with x h0 h1
      simp only [Pi.add_apply, RCLike.inner_apply, h0, h1, Fin.sum_univ_two,
        map_add, map_mul, RCLike.star_def]
      have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
      have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
        have hpq := congrFun (congrFun hSH.eq q) p
        simpa [conjTranspose_apply, RCLike.star_def] using hpq
      rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
      have hw00 := congrFun (congrFun hS2 0) 0
      have hw01 := congrFun (congrFun hS2 0) 1
      have hw10 := congrFun (congrFun hS2 1) 0
      have hw11 := congrFun (congrFun hS2 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
      rw [← hw00, ← hw01, ← hw10, ← hw11]
      ring
    have hcomm : (∫ x : Circle1,
        (∑ j : Fin 2, star ((uf j : Circle1 → ℂ) x) *
          (∑ k : Fin 2, circleTildeW x j k * (uf k : Circle1 → ℂ) x)) ∂haar1).re =
        ∫ x : Circle1,
          (∑ j : Fin 2, star ((uf j : Circle1 → ℂ) x) *
            (∑ k : Fin 2, circleTildeW x j k * (uf k : Circle1 → ℂ) x)).re ∂haar1 := by
      simpa using (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hcomm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((constH2 u).ofLp 0) (f.ofLp 0),
      Lp.coeFn_add ((constH2 u).ofLp 1) (f.ofLp 1),
      constH2_apply_coeFn u 0, constH2_apply_coeFn u 1] with x ha0 ha1 hc0 hc1
    have huf0 : (uf.ofLp 0 : Circle1 → ℂ) x = u 0 + (f.ofLp 0 : Circle1 → ℂ) x := by
      change (((constH2 u).ofLp 0 + f.ofLp 0 : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
      rw [ha0, Pi.add_apply, hc0]
    have huf1 : (uf.ofLp 1 : Circle1 → ℂ) x = u 1 + (f.ofLp 1 : Circle1 → ℂ) x := by
      change (((constH2 u).ofLp 1 + f.ofLp 1 : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
      rw [ha1, Pi.add_apply, hc1]
    simp only [vecQuad, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, huf0, huf1]
  rw [hnorm_uf]
  -- Pointwise lower bound:
  -- `(vecQuad (circleTildeW x) (u + f(x))).re ≥ (vecQuad (circleTildeW x) u).re + 2 * (star u ⬝ᵥ (circleTildeW x *ᵥ f(x))).re + (19/20) * (‖f₀(x)‖² + ‖f₁(x)‖²)`!
  let term0 : Circle1 → ℝ := fun x => (vecQuad (circleTildeW x) u).re
  let term1 : Circle1 → ℝ := fun x =>
    2 * (star u ⬝ᵥ (circleTildeW x *ᵥ (fun i => (f i : Circle1 → ℂ) x))).re
  let term2 : Circle1 → ℝ := fun x =>
    (19 / 20 : ℝ) * (‖(f 0 : Circle1 → ℂ) x‖ ^ 2 + ‖(f 1 : Circle1 → ℂ) x‖ ^ 2)
  have hpw_ge : ∀ x : Circle1,
      term0 x + term1 x + term2 x ≤
      (vecQuad (circleTildeW x) (fun i => u i + (f i : Circle1 → ℂ) x)).re := by
    intro x
    let fx : Fin 2 → ℂ := fun i => (f i : Circle1 → ℂ) x
    have hsplit_v : (fun i : Fin 2 => u i + fx i) = u + fx := rfl
    rw [hsplit_v]
    have hWH : (circleTildeW x).IsHermitian := tildeW_isHermitian x
    have hexp : (vecQuad (circleTildeW x) (u + fx)).re =
        (vecQuad (circleTildeW x) u).re + (vecQuad (circleTildeW x) fx).re +
        2 * (star u ⬝ᵥ (circleTildeW x *ᵥ fx)).re := by
      unfold vecQuad
      rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re]
      have hsym : (star fx ⬝ᵥ (circleTildeW x *ᵥ u)).re = (star u ⬝ᵥ (circleTildeW x *ᵥ fx)).re := by
        have h1 : star fx ⬝ᵥ (circleTildeW x *ᵥ u) = star (star u ⬝ᵥ (circleTildeW x *ᵥ fx)) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
            star_star]
          have h01 := congrFun (congrFun hWH.eq 0) 1
          have h10 := congrFun (congrFun hWH.eq 1) 0
          have h00 := congrFun (congrFun hWH.eq 0) 0
          have h11 := congrFun (congrFun hWH.eq 1) 1
          simp only [conjTranspose_apply] at h01 h10 h00 h11
          rw [h00, h01, h10, h11]
          ring
        rw [h1, RCLike.star_def, Complex.conj_re]
      linarith
    rw [hexp]
    have hge_fx := tildeW_quad_ge x fx
    simp only [Fin.sum_univ_two] at hge_fx
    unfold term0 term1 term2
    linarith
  -- Integrability and exact integrals of `term0`, `term1`, `term2`:
  have hχ1_int : Integrable chiQuarter1 haar1 := by
    refine (integrable_const (1 : ℝ)).mono' measurable_chiQuarter1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    simp only [chiQuarter1, AddCircle.liftIco_coe_apply ht']
    split_ifs <;> simp
  have hχ2_int : Integrable chiQuarter2 haar1 := by
    refine (integrable_const (1 : ℝ)).mono' measurable_chiQuarter2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    simp only [chiQuarter2, AddCircle.liftIco_coe_apply ht']
    split_ifs <;> simp
  have hterm0_eq : ∀ x : Circle1,
      term0 x = (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
        (1 / 20 : ℝ) * (vecQuad pauliZ u).re * chiQuarter1 x +
        (1 / 20 : ℝ) * (vecQuad pauliX u).re * chiQuarter2 x := by
    intro x
    unfold term0 circleTildeW circleW
    simp only [vecQuad, smul_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re]
    have hZim : (star u ⬝ᵥ (pauliZ *ᵥ u)).im = 0 :=
      vecQuad_im_zero_of_hermitian
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, mat2, conjTranspose_apply]) u
    have hXim : (star u ⬝ᵥ (pauliX *ᵥ u)).im = 0 :=
      vecQuad_im_zero_of_hermitian
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, mat2, conjTranspose_apply]) u
    have eZ : (1 / 20 : ℂ) * (((chiQuarter1 x : ℝ) : ℂ) * (star u ⬝ᵥ (pauliZ *ᵥ u))) =
        ((((1 / 20 : ℝ) * chiQuarter1 x : ℝ)) : ℂ) * (star u ⬝ᵥ (pauliZ *ᵥ u)) := by
      push_cast; ring
    have eX : (1 / 20 : ℂ) * (((chiQuarter2 x : ℝ) : ℂ) * (star u ⬝ᵥ (pauliX *ᵥ u))) =
        ((((1 / 20 : ℝ) * chiQuarter2 x : ℝ)) : ℂ) * (star u ⬝ᵥ (pauliX *ᵥ u)) := by
      push_cast; ring
    rw [eZ, eX, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, hZim, hXim]
    ring
  have hint_term0 : Integrable term0 haar1 := by
    have : term0 = fun x => (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
        (1 / 20 : ℝ) * (vecQuad pauliZ u).re * chiQuarter1 x +
        (1 / 20 : ℝ) * (vecQuad pauliX u).re * chiQuarter2 x := funext hterm0_eq
    rw [this]
    exact ((integrable_const _).add (hχ1_int.const_mul _)).add (hχ2_int.const_mul _)
  have hval_term0 : ∫ x : Circle1, term0 x ∂haar1 =
      (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
      (1 / 80 : ℝ) * (vecQuad pauliZ u).re +
      (1 / 80 : ℝ) * (vecQuad pauliX u).re := by
    have : term0 = fun x => (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
        (1 / 20 : ℝ) * (vecQuad pauliZ u).re * chiQuarter1 x +
        (1 / 20 : ℝ) * (vecQuad pauliX u).re * chiQuarter2 x := funext hterm0_eq
    rw [this,
      integral_add (f := fun x => (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
        (1 / 20 : ℝ) * (vecQuad pauliZ u).re * chiQuarter1 x)
        (g := fun x => (1 / 20 : ℝ) * (vecQuad pauliX u).re * chiQuarter2 x)
        ((integrable_const _).add (hχ1_int.const_mul _)) (hχ2_int.const_mul _),
      integral_add (f := fun _ => (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re)
        (g := fun x => (1 / 20 : ℝ) * (vecQuad pauliZ u).re * chiQuarter1 x)
        (integrable_const _) (hχ1_int.const_mul _),
      integral_const, integral_const_mul, integral_const_mul,
      integral_chiQuarter1.1, integral_chiQuarter2]
    simp; ring
  -- Define `Wu : Circle1 → Fin 2 → ℂ := fun x => circleW x *ᵥ u`:
  let Wu : Circle1 → Fin 2 → ℂ := fun x => circleW x *ᵥ u
  have hWu_memLp : ∀ i : Fin 2, MemLp (fun x => Wu x i) 2 haar1 := by
    intro i
    have hmeas : AEStronglyMeasurable (fun x => Wu x i) haar1 := by
      simp only [Wu, circleW, mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hm1 : AEStronglyMeasurable (fun x => ((chiQuarter1 x : ℝ) : ℂ)) haar1 :=
        (Complex.continuous_ofReal.measurable.comp measurable_chiQuarter1).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun x => ((chiQuarter2 x : ℝ) : ℂ)) haar1 :=
        (Complex.continuous_ofReal.measurable.comp measurable_chiQuarter2).aestronglyMeasurable
      exact (((hm1.mul aestronglyMeasurable_const).add
          (hm2.mul aestronglyMeasurable_const)).mul aestronglyMeasurable_const).add
        (((hm1.mul aestronglyMeasurable_const).add
          (hm2.mul aestronglyMeasurable_const)).mul aestronglyMeasurable_const)
    refine MemLp.of_bound hmeas (2 * ‖u 0‖ + 2 * ‖u 1‖) (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using ht
    simp only [Wu, circleW, chiQuarter1, chiQuarter2, AddCircle.liftIco_coe_apply ht',
      mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pauliZ, pauliX, mat2]
    have htri0 : ‖u 0 + u 1‖ ≤ ‖u 0‖ + ‖u 1‖ := norm_add_le (u 0) (u 1)
    have htri1 : ‖-(u 1) + u 0‖ ≤ ‖u 1‖ + ‖u 0‖ := by
      simpa [norm_neg] using norm_add_le (-(u 1)) (u 0)
    fin_cases i
    · split_ifs <;> simp <;> linarith [norm_nonneg (u 0), norm_nonneg (u 1), htri0]
    · split_ifs <;> simp <;> linarith [norm_nonneg (u 0), norm_nonneg (u 1), htri1]
  have hterm1_eq : ∀ x : Circle1,
      term1 x = 2 * ((star (u 0) * (f 0 : Circle1 → ℂ) x +
          star (u 1) * (f 1 : Circle1 → ℂ) x).re) +
        (1 / 10 : ℝ) * ((star (Wu x 0) * (f 0 : Circle1 → ℂ) x +
          star (Wu x 1) * (f 1 : Circle1 → ℂ) x).re) := by
    intro x
    let f0 := (f 0 : Circle1 → ℂ) x
    let f1 := (f 1 : Circle1 → ℂ) x
    have hdotW : star u ⬝ᵥ (circleW x *ᵥ (fun i => (f i : Circle1 → ℂ) x)) =
        star (Wu x 0) * f0 + star (Wu x 1) * f1 := by
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Wu, circleW, pauliZ, pauliX, mat2, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, f0, f1,
        star_add, star_mul', star_neg, star_one, star_zero,
        RCLike.star_def, Complex.conj_ofReal, h10_ne, ↓reduceIte]
      ring
    have hdot1 : star u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (fun i => (f i : Circle1 → ℂ) x)) =
        star (u 0) * f0 + star (u 1) * f1 := by
      simp [dotProduct, Fin.sum_univ_two, f0, f1]
    unfold term1 circleTildeW
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot1, hdotW,
      Complex.add_re]
    have e20 : (1 / 20 : ℂ) * (star (Wu x 0) * f0 + star (Wu x 1) * f1) =
        (((1 / 20 : ℝ)) : ℂ) * (star (Wu x 0) * f0 + star (Wu x 1) * f1) := by
      push_cast; rfl
    rw [e20, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hint_uf_i : ∀ i : Fin 2,
      Integrable (fun x : Circle1 => (star (u i) * (f i : Circle1 → ℂ) x).re) haar1 := fun i =>
    (((Lp.memLp (f i)).integrable one_le_two).const_mul (star (u i))).re
  have hint_Wuf_i : ∀ i : Fin 2,
      Integrable (fun x : Circle1 => (star (Wu x i) * (f i : Circle1 → ℂ) x).re) haar1 := fun i => by
    have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hWu_memLp i).toLp _) (f i)).re
    refine h.congr ?_
    filter_upwards [(hWu_memLp i).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, hx, RCLike.star_def, mul_comm]; rfl
  have hint_term1 : Integrable term1 haar1 := by
    have : term1 = fun x =>
        2 * ((star (u 0) * (f 0 : Circle1 → ℂ) x).re + (star (u 1) * (f 1 : Circle1 → ℂ) x).re) +
        (1 / 10 : ℝ) * ((star (Wu x 0) * (f 0 : Circle1 → ℂ) x).re +
          (star (Wu x 1) * (f 1 : Circle1 → ℂ) x).re) := by
      ext x; rw [hterm1_eq x, Complex.add_re, Complex.add_re]
    rw [this]
    exact (((hint_uf_i 0).add (hint_uf_i 1)).const_mul 2).add
      (((hint_Wuf_i 0).add (hint_Wuf_i 1)).const_mul (1 / 10 : ℝ))
  have hint_f_sq : ∀ i : Fin 2,
      Integrable (fun x : Circle1 => ‖(f i : Circle1 → ℂ) x‖ ^ 2) haar1 := fun i => by
    have h := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (f i) (f i)).re
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hint_term2 : Integrable term2 haar1 :=
    ((hint_f_sq 0).add (hint_f_sq 1)).const_mul (19 / 20 : ℝ)
  have hint_rhs_uf : Integrable (fun x : Circle1 =>
      (vecQuad (circleTildeW x) (fun i => u i + (f i : Circle1 → ℂ) x)).re) haar1 := by
    have h := ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS uf 0) (opMS uf 0)).add
      (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (opMS uf 1) (opMS uf 1))).re
    refine h.congr ?_
    filter_upwards [opMS_apply_coeFn uf 0, opMS_apply_coeFn uf 1,
      Lp.coeFn_add ((constH2 u).ofLp 0) (f.ofLp 0),
      Lp.coeFn_add ((constH2 u).ofLp 1) (f.ofLp 1),
      constH2_apply_coeFn u 0, constH2_apply_coeFn u 1] with x h0 h1 ha0 ha1 hc0 hc1
    have huf0 : (uf.ofLp 0 : Circle1 → ℂ) x = u 0 + (f.ofLp 0 : Circle1 → ℂ) x := by
      change (((constH2 u).ofLp 0 + f.ofLp 0 : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
      rw [ha0, Pi.add_apply, hc0]
    have huf1 : (uf.ofLp 1 : Circle1 → ℂ) x = u 1 + (f.ofLp 1 : Circle1 → ℂ) x := by
      change (((constH2 u).ofLp 1 + f.ofLp 1 : Lp ℂ 2 haar1) : Circle1 → ℂ) x = _
      rw [ha1, Pi.add_apply, hc1]
    change (⟪((opMS uf).ofLp 0 : Circle1 → ℂ) x, ((opMS uf).ofLp 0 : Circle1 → ℂ) x⟫ +
        ⟪((opMS uf).ofLp 1 : Circle1 → ℂ) x, ((opMS uf).ofLp 1 : Circle1 → ℂ) x⟫).re = _
    congr 1
    rw [RCLike.inner_apply, RCLike.inner_apply, h0, h1]
    simp only [Fin.sum_univ_two, map_add, map_mul, vecQuad, mulVec, dotProduct, Pi.star_apply,
      RCLike.star_def, huf0, huf1]
    have ⟨hSH, hS2, _, _⟩ := tildeWSqrt_props x
    have hsym : ∀ p q : Fin 2, (starRingEnd ℂ) (tildeWSqrt x p q) = tildeWSqrt x q p := fun p q => by
      have hpq := congrFun (congrFun hSH.eq q) p
      simpa [conjTranspose_apply, RCLike.star_def] using hpq
    rw [hsym 0 0, hsym 0 1, hsym 1 0, hsym 1 1]
    have hw00 := congrFun (congrFun hS2 0) 0
    have hw01 := congrFun (congrFun hS2 0) 1
    have hw10 := congrFun (congrFun hS2 1) 0
    have hw11 := congrFun (congrFun hS2 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hw00 hw01 hw10 hw11
    rw [← hw00, ← hw01, ← hw10, ← hw11]
    ring
  -- Mode-by-mode completing the square on `∫ (term1 + term2) ∂haar1`!
  have huf_zero : ∀ i : Fin 2,
      ∫ x : Circle1, (star (u i) * (f i : Circle1 → ℂ) x).re ∂haar1 = 0 := by
    intro i
    have hc_int : Integrable (fun x : Circle1 => star (u i) * (f i : Circle1 → ℂ) x) haar1 :=
      ((Lp.memLp (f i)).integrable one_le_two).const_mul (star (u i))
    have hre : ∫ x : Circle1, (star (u i) * (f i : Circle1 → ℂ) x).re ∂haar1 =
        (∫ x : Circle1, star (u i) * (f i : Circle1 → ℂ) x ∂haar1).re := by
      simpa using (Complex.reCLM.integral_comp_comm hc_int)
    rw [hre, integral_const_mul]
    have hf0 : ∫ x : Circle1, (f i : Circle1 → ℂ) x ∂haar1 =
        fourierCoeff (f i : Circle1 → ℂ) 0 := by
      simp [fourierCoeff]
    rw [hf0, (mem_posFreqSubmodule1_iff (f i)).mp (hf_mem i) 0 le_rfl, mul_zero, Complex.zero_re]
  have hcts_coord : ∀ i : Fin 2,
      Summable (fun m : ℕ => ‖fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)‖ ^ 2) ∧
      -(1 / 380 : ℝ) *
        (∑' m : ℕ, ‖fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)‖ ^ 2) ≤
      (1 / 10 : ℝ) * (∫ x : Circle1, (star (Wu x i) * (f i : Circle1 → ℂ) x).re ∂haar1) +
      (19 / 20 : ℝ) * (∫ x : Circle1, ‖(f i : Circle1 → ℂ) x‖ ^ 2 ∂haar1) := by
    intro i
    have hW_parseval := @hasSum_sq_fourierCoeff (1 : ℝ) instFactZeroLtOne ((hWu_memLp i).toLp _)
    have hW_fc : ∀ n : ℤ,
        fourierCoeff (((hWu_memLp i).toLp _) : Circle1 → ℂ) n =
        fourierCoeff (fun x => Wu x i) n :=
      fun n => congrFun (fourierCoeff_congr_ae (hWu_memLp i).coeFn_toLp) n
    simp_rw [hW_fc] at hW_parseval
    have hsum_Wu : Summable (fun m : ℕ =>
        ‖fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)‖ ^ 2) :=
      hW_parseval.summable.comp_injective (fun a b hab => by omega)
    have hf_parseval := @hasSum_sq_fourierCoeff (1 : ℝ) instFactZeroLtOne (f i)
    have hsum_fi : Summable (fun m : ℕ =>
        ‖fourierCoeff (f i : Circle1 → ℂ) ((m + 1 : ℕ) : ℤ)‖ ^ 2) :=
      hf_parseval.summable.comp_injective (fun a b hab => by omega)
    have hf_le0 : ∀ n : ℤ, n ≤ 0 → fourierCoeff (f i : Circle1 → ℂ) n = 0 :=
      (mem_posFreqSubmodule1_iff (f i)).mp (hf_mem i)
    have hf_norm_tsum : ∫ x : Circle1, ‖(f i : Circle1 → ℂ) x‖ ^ 2 ∂haar1 =
        ∑' m : ℕ, ‖fourierCoeff (f i : Circle1 → ℂ) ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
      have hsp := tsum_int_split hf_parseval.summable
      rw [hf_parseval.tsum_eq, hf_le0 0 le_rfl] at hsp
      have hneg0 : (∑' m : ℕ, ‖fourierCoeff (f i : Circle1 → ℂ) (-((m + 1 : ℕ) : ℤ))‖ ^ 2) = 0 := by
        have : (fun m : ℕ => ‖fourierCoeff (f i : Circle1 → ℂ) (-((m + 1 : ℕ) : ℤ))‖ ^ 2) =
            fun _ => 0 := by
          ext m; rw [hf_le0 (-((m + 1 : ℕ) : ℤ)) (by omega)]; simp
        rw [this, tsum_zero]
      rw [hneg0] at hsp
      simpa using hsp
    have hinner_hs := l2_inner_hasSum_fourier (hWu_memLp i) (Lp.memLp (f i))
    have hinner_re_hs : HasSum
        (fun n : ℤ => (star (fourierCoeff (fun x => Wu x i) n) *
          fourierCoeff (f i : Circle1 → ℂ) n).re)
        (∫ x : Circle1, (star (Wu x i) * (f i : Circle1 → ℂ) x).re ∂haar1) := by
      have hmapped := hinner_hs.map (Complex.reCLM.toAddMonoidHom) Complex.reCLM.continuous
      have hc_int : Integrable (fun x : Circle1 => star (Wu x i) * (f i : Circle1 → ℂ) x) haar1 := by
        have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hWu_memLp i).toLp _) (f i)
        refine h.congr ?_
        filter_upwards [(hWu_memLp i).coeFn_toLp] with x hx
        rw [RCLike.inner_apply, hx, RCLike.star_def, mul_comm]
      have hre : (∫ x : Circle1, star (Wu x i) * (f i : Circle1 → ℂ) x ∂haar1).re =
          ∫ x : Circle1, (star (Wu x i) * (f i : Circle1 → ℂ) x).re ∂haar1 := by
        simpa using (Complex.reCLM.integral_comp_comm hc_int).symm
      rw [← hre]
      exact hmapped
    have hsum_cross_pos : Summable (fun m : ℕ =>
        (star (fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)) *
          fourierCoeff (f i : Circle1 → ℂ) ((m + 1 : ℕ) : ℤ)).re) :=
      hinner_re_hs.summable.comp_injective (fun a b hab => by omega)
    have hinner_tsum : ∫ x : Circle1, (star (Wu x i) * (f i : Circle1 → ℂ) x).re ∂haar1 =
        ∑' m : ℕ, (star (fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)) *
          fourierCoeff (f i : Circle1 → ℂ) ((m + 1 : ℕ) : ℤ)).re := by
      have hsp := tsum_int_split hinner_re_hs.summable
      rw [hinner_re_hs.tsum_eq, hf_le0 0 le_rfl] at hsp
      have hneg0 : (∑' m : ℕ,
          (star (fourierCoeff (fun x => Wu x i) (-((m + 1 : ℕ) : ℤ))) *
            fourierCoeff (f i : Circle1 → ℂ) (-((m + 1 : ℕ) : ℤ))).re) = 0 := by
        have : (fun m : ℕ =>
            (star (fourierCoeff (fun x => Wu x i) (-((m + 1 : ℕ) : ℤ))) *
              fourierCoeff (f i : Circle1 → ℂ) (-((m + 1 : ℕ) : ℤ))).re) = fun _ => 0 := by
          ext m; rw [hf_le0 (-((m + 1 : ℕ) : ℤ)) (by omega)]; simp
        rw [this, tsum_zero]
      rw [hneg0] at hsp
      simpa using hsp
    refine ⟨hsum_Wu, ?_⟩
    rw [hinner_tsum, hf_norm_tsum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (hsum_cross_pos.mul_left _) (hsum_fi.mul_left _)]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (hsum_Wu.mul_left _) ((hsum_cross_pos.mul_left _).add (hsum_fi.mul_left _))
    let a : ℂ := fourierCoeff (fun x => Wu x i) ((m + 1 : ℕ) : ℤ)
    let b : ℂ := fourierCoeff (f i : Circle1 → ℂ) ((m + 1 : ℕ) : ℤ)
    change -(1 / 380 : ℝ) * ‖a‖ ^ 2 ≤ (1 / 10 : ℝ) * (star a * b).re + (19 / 20 : ℝ) * ‖b‖ ^ 2
    have hnorm_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    let w : ℂ := ((19 / 20 : ℂ)) * b + ((1 / 20 : ℂ)) * a
    have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have hw_exp : ‖w‖ ^ 2 =
        (361 / 400 : ℝ) * ‖b‖ ^ 2 + (19 / 200 : ℝ) * (star a * b).re +
        (1 / 400 : ℝ) * ‖a‖ ^ 2 := by
      rw [← hnorm_re w]
      have hsym : (star b * a).re = (star a * b).re := by
        have : star b * a = star (star a * b) := by simp [mul_comm]
        rw [this, RCLike.star_def, Complex.conj_re]
      have ew : star w * w =
          (((361 / 400 : ℝ)) : ℂ) * (star b * b) +
          (((19 / 400 : ℝ)) : ℂ) * (star a * b + star b * a) +
          (((1 / 400 : ℝ)) : ℂ) * (star a * a) := by
        simp only [w, star_add, star_mul', star_div₀, star_ofNat, star_one]
        push_cast
        ring
      have hre_mul : ∀ (r : ℝ) (z : ℂ), (((r : ℝ) : ℂ) * z).re = r * z.re :=
        fun r z => by simp [Complex.mul_re]
      rw [ew, Complex.add_re, Complex.add_re, hre_mul, hre_mul, hre_mul,
        Complex.add_re, hsym, hnorm_re b, hnorm_re a]
      ring
    linarith
  -- Compute `fourierCoeff (Wu · 0) n` and `fourierCoeff (Wu · 1) n`, and sum their squared norms!
  let c1 : ℤ → ℂ := fourierCoeff (fun x => ((chiQuarter1 x : ℝ) : ℂ))
  let c2 : ℤ → ℂ := fourierCoeff (fun x => ((chiQuarter2 x : ℝ) : ℂ))
  let q4 : Circle1 := (((1 / 4 : ℝ)) : Circle1)
  have hχ1C_int : Integrable (fun x : Circle1 => ((chiQuarter1 x : ℝ) : ℂ)) haar1 :=
    hχ1_int.ofReal
  have hχ2C_int : Integrable (fun x : Circle1 => ((chiQuarter2 x : ℝ) : ℂ)) haar1 :=
    hχ2_int.ofReal
  have hWu0_fc : ∀ n : ℤ,
      fourierCoeff (fun x => Wu x 0) n = u 0 * c1 n + u 1 * c2 n := by
    intro n
    have heq : (fun x : Circle1 => Wu x 0) =
        (fun x => u 0 * ((chiQuarter1 x : ℝ) : ℂ)) +
        (fun x => u 1 * ((chiQuarter2 x : ℝ) : ℂ)) := by
      ext x
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Pi.add_apply, Wu, circleW, pauliZ, pauliX, mat2, mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        h10_ne, ↓reduceIte]
      ring
    rw [heq, congrFun (fourierCoeff.add (hχ1C_int.const_mul _) (hχ2C_int.const_mul _)) n,
      Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
  have hWu1_fc : ∀ n : ℤ,
      fourierCoeff (fun x => Wu x 1) n = (-u 1) * c1 n + u 0 * c2 n := by
    intro n
    have heq : (fun x : Circle1 => Wu x 1) =
        (fun x => (-u 1) * ((chiQuarter1 x : ℝ) : ℂ)) +
        (fun x => u 0 * ((chiQuarter2 x : ℝ) : ℂ)) := by
      ext x
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Pi.add_apply, Wu, circleW, pauliZ, pauliX, mat2, mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        h10_ne, ↓reduceIte]
      ring
    rw [heq, congrFun (fourierCoeff.add (hχ1C_int.const_mul _) (hχ2C_int.const_mul _)) n,
      Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
  let cross : ℕ → ℝ := fun m =>
    (Complex.I * (fourier (-((m + 1 : ℕ) : ℤ)) q4 -
      star (fourier (-((m + 1 : ℕ) : ℤ)) q4))).re * ‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2
  have hWu_sq_mode : ∀ m : ℕ,
      ‖fourierCoeff (fun x => Wu x 0) ((m + 1 : ℕ) : ℤ)‖ ^ 2 +
      ‖fourierCoeff (fun x => Wu x 1) ((m + 1 : ℕ) : ℤ)‖ ^ 2 =
      (‖c1 ((m + 1 : ℕ) : ℤ)‖ ^ 2 + ‖c2 ((m + 1 : ℕ) : ℤ)‖ ^ 2) *
        (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
      cross m * (vecQuad pauliY u).re := by
    intro m
    let n : ℤ := ((m + 1 : ℕ) : ℤ)
    rw [hWu0_fc n, hWu1_fc n]
    have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hc2_eq : c2 n = fourier (-n) q4 * c1 n := fourierCoeff_chiQuarter2_eq n
    rw [hnorm_re, hnorm_re]
    have halg : star (u 0 * c1 n + u 1 * c2 n) * (u 0 * c1 n + u 1 * c2 n) +
        star ((-u 1) * c1 n + u 0 * c2 n) * ((-u 1) * c1 n + u 0 * c2 n) =
        (star (c1 n) * c1 n + star (c2 n) * c2 n) * (star (u 0) * u 0 + star (u 1) * u 1) +
        (Complex.I * (fourier (-n) q4 - star (fourier (-n) q4))) *
          (star (c1 n) * c1 n) *
          ((-Complex.I) * (star (u 0) * u 1 - star (u 1) * u 0)) := by
      rw [hc2_eq]
      simp only [star_add, star_mul', star_neg]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hre_alg := congrArg Complex.re halg
    rw [Complex.add_re] at hre_alg
    rw [hre_alg, Complex.add_re]
    have hquad1 : star (u 0) * u 0 + star (u 1) * u 1 =
        ((((vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re : ℝ)) : ℂ) := by
      have h1 : star (u 0) * u 0 = (((‖u 0‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : star (u 1) * u 1 = (((‖u 1‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hq : (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
        simp only [vecQuad, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          Complex.add_re, ← hnorm_re]
      rw [h1, h2, hq]; push_cast; rfl
    have hc_diag : star (c1 n) * c1 n + star (c2 n) * c2 n =
        (((‖c1 n‖ ^ 2 + ‖c2 n‖ ^ 2 : ℝ)) : ℂ) := by
      have h1 : star (c1 n) * c1 n = (((‖c1 n‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : star (c2 n) * c2 n = (((‖c2 n‖ ^ 2 : ℝ)) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, h2]; push_cast; rfl
    have hc1_sq : star (c1 n) * c1 n = (((‖c1 n‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hquadY : (-Complex.I) * (star (u 0) * u 1 - star (u 1) * u 0) =
        ((((vecQuad pauliY u).re : ℝ)) : ℂ) := by
      have hYeq : vecQuad pauliY u = (-Complex.I) * (star (u 0) * u 1 - star (u 1) * u 0) := by
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        simp only [vecQuad, pauliY, mat2, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          h10_ne, ↓reduceIte]
        ring
      have hYim : (vecQuad pauliY u).im = 0 :=
        vecQuad_im_zero_of_hermitian
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, mat2, conjTranspose_apply]) u
      rw [← hYeq]
      exact Complex.ext rfl (by simp [hYim])
    have hIf_im : (Complex.I * (fourier (-n) q4 - star (fourier (-n) q4))).im = 0 := by
      let z := fourier (-n) q4
      change (Complex.I * (z - star z)).im = 0
      simp [RCLike.star_def]
    have hIf_eq : Complex.I * (fourier (-n) q4 - star (fourier (-n) q4)) =
        ((((Complex.I * (fourier (-n) q4 - star (fourier (-n) q4))).re : ℝ)) : ℂ) :=
      Complex.ext rfl (by rw [hIf_im, Complex.ofReal_im])
    rw [hc_diag, hquad1, hc1_sq, hquadY, hIf_eq]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, cross, n]
  -- Evaluate total positive-frequency `Wu` series:
  have ⟨hsum_c1, htsum_c1, htsum_c2⟩ := tsum_chiQuarter_pos_sq
  have hsum_c2 : Summable (fun m : ℕ => ‖c2 ((m + 1 : ℕ) : ℤ)‖ ^ 2) := by
    refine hsum_c1.congr fun m => ?_
    dsimp only [c2]
    rw [fourierCoeff_chiQuarter2_eq, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  have ⟨hsum_cross, hcross_gt, hcross_lt⟩ := catalan_cross_series_bounds
  have hWu_tsum :
      (∑' m : ℕ, ‖fourierCoeff (fun x => Wu x 0) ((m + 1 : ℕ) : ℤ)‖ ^ 2) +
      (∑' m : ℕ, ‖fourierCoeff (fun x => Wu x 1) ((m + 1 : ℕ) : ℤ)‖ ^ 2) =
      (3 / 16 : ℝ) * (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
      (∑' m : ℕ, cross m) * (vecQuad pauliY u).re := by
    rw [← Summable.tsum_add (hcts_coord 0).1 (hcts_coord 1).1]
    simp_rw [hWu_sq_mode]
    rw [Summable.tsum_add ((hsum_c1.add hsum_c2).mul_right _) (hsum_cross.mul_right _),
      tsum_mul_right, tsum_mul_right, Summable.tsum_add hsum_c1 hsum_c2,
      htsum_c1, htsum_c2]
    ring
  -- Combine integrals of `term0`, `term1`, `term2`:
  have hint_total_ge :
      ∫ x : Circle1, term0 x ∂haar1 +
      (∫ x : Circle1, term1 x ∂haar1 + ∫ x : Circle1, term2 x ∂haar1) ≤
      ∫ x : Circle1,
        (vecQuad (circleTildeW x) (fun i => u i + (f i : Circle1 → ℂ) x)).re ∂haar1 := by
    have h1 := integral_mono (hint_term0.add (hint_term1.add hint_term2)) hint_rhs_uf
      (fun x => by
        change term0 x + (term1 x + term2 x) ≤ _
        linarith [hpw_ge x])
    simp only [Pi.add_apply] at h1
    rwa [integral_add (f := term0) (g := fun x => term1 x + term2 x)
        hint_term0 (hint_term1.add hint_term2),
      integral_add hint_term1 hint_term2] at h1
  have hterm12_split :
      ∫ x : Circle1, term1 x ∂haar1 + ∫ x : Circle1, term2 x ∂haar1 =
      ((1 / 10 : ℝ) * (∫ x : Circle1, (star (Wu x 0) * (f 0 : Circle1 → ℂ) x).re ∂haar1) +
        (19 / 20 : ℝ) * (∫ x : Circle1, ‖(f 0 : Circle1 → ℂ) x‖ ^ 2 ∂haar1)) +
      ((1 / 10 : ℝ) * (∫ x : Circle1, (star (Wu x 1) * (f 1 : Circle1 → ℂ) x).re ∂haar1) +
        (19 / 20 : ℝ) * (∫ x : Circle1, ‖(f 1 : Circle1 → ℂ) x‖ ^ 2 ∂haar1)) := by
    have ht1 : term1 = fun x =>
        2 * ((star (u 0) * (f 0 : Circle1 → ℂ) x).re + (star (u 1) * (f 1 : Circle1 → ℂ) x).re) +
        (1 / 10 : ℝ) * ((star (Wu x 0) * (f 0 : Circle1 → ℂ) x).re +
          (star (Wu x 1) * (f 1 : Circle1 → ℂ) x).re) := by
      ext x; rw [hterm1_eq x, Complex.add_re, Complex.add_re]
    have h_u01 : Integrable (fun x => (star (u 0) * (f 0 : Circle1 → ℂ) x).re +
        (star (u 1) * (f 1 : Circle1 → ℂ) x).re) haar1 := (hint_uf_i 0).add (hint_uf_i 1)
    have h_W01 : Integrable (fun x => (star (Wu x 0) * (f 0 : Circle1 → ℂ) x).re +
        (star (Wu x 1) * (f 1 : Circle1 → ℂ) x).re) haar1 := (hint_Wuf_i 0).add (hint_Wuf_i 1)
    rw [ht1, integral_add (h_u01.const_mul 2) (h_W01.const_mul (1 / 10 : ℝ)),
      integral_const_mul, integral_const_mul,
      integral_add (hint_uf_i 0) (hint_uf_i 1),
      integral_add (hint_Wuf_i 0) (hint_Wuf_i 1),
      huf_zero 0, huf_zero 1]
    unfold term2
    rw [integral_const_mul, integral_add (hint_f_sq 0) (hint_f_sq 1)]
    ring
  -- Bound `|(vecQuad pauliY u).re| ≤ (vecQuad 1 u).re`!
  have hY_abs_le : |(vecQuad pauliY u).re| ≤ (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re := by
    have hnorm_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hq1 : (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      simp only [vecQuad, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Complex.add_re, hnorm_re]
    have hqY_le : |(vecQuad pauliY u).re| ≤ 2 * ‖u 0‖ * ‖u 1‖ := by
      have hYeq : vecQuad pauliY u = (-Complex.I) * (star (u 0) * u 1 - star (u 1) * u 0) := by
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        simp only [vecQuad, pauliY, mat2, mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          h10_ne, ↓reduceIte]
        ring
      calc |(vecQuad pauliY u).re|
          ≤ ‖vecQuad pauliY u‖ := Complex.abs_re_le_norm _
        _ ≤ 2 * ‖u 0‖ * ‖u 1‖ := by
            rw [hYeq, norm_mul, norm_neg, Complex.norm_I, one_mul]
            refine le_trans (norm_sub_le _ _) ?_
            rw [norm_mul, norm_mul, norm_star, norm_star]
            linarith
    rw [hq1]
    nlinarith [sq_nonneg (‖u 0‖ - ‖u 1‖)]
  -- Final rational Weyl margin assembly!
  have hH_cts_quad : (vecQuad H_cts u).re =
      (3798117 / 3800000 : ℝ) * (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re +
      (1 / 80 : ℝ) * (vecQuad pauliX u).re +
      (1 / 80 : ℝ) * (vecQuad pauliZ u).re -
      (467 / 1900000 : ℝ) * (vecQuad pauliY u).re := by
    have h1im : (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).im = 0 :=
      vecQuad_im_zero_of_hermitian isHermitian_one u
    have hXim : (vecQuad pauliX u).im = 0 :=
      vecQuad_im_zero_of_hermitian
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, mat2, conjTranspose_apply]) u
    have hZim : (vecQuad pauliZ u).im = 0 :=
      vecQuad_im_zero_of_hermitian
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, mat2, conjTranspose_apply]) u
    have hYim : (vecQuad pauliY u).im = 0 :=
      vecQuad_im_zero_of_hermitian
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, mat2, conjTranspose_apply]) u
    have hexp_cts : vecQuad H_cts u =
        (((3798117 / 3800000 : ℝ)) : ℂ) * vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u +
        (((1 / 80 : ℝ)) : ℂ) * vecQuad pauliX u +
        (((1 / 80 : ℝ)) : ℂ) * vecQuad pauliZ u -
        (((467 / 1900000 : ℝ)) : ℂ) * vecQuad pauliY u := by
      unfold H_cts vecQuad
      simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      push_cast; ring
    rw [hexp_cts, Complex.sub_re, Complex.add_re, Complex.add_re,
      Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, h1im, hXim, hZim, hYim, mul_zero, sub_zero]
  let cY : ℝ := ∑' m : ℕ, cross m
  have hcY_diff : |cY - (934 / 10000 : ℝ)| ≤ (8 / 10000 : ℝ) := by
    rw [abs_le]
    change -(8 / 10000 : ℝ) ≤ (∑' m : ℕ, cross m) - (934 / 10000 : ℝ) ∧
      (∑' m : ℕ, cross m) - (934 / 10000 : ℝ) ≤ (8 / 10000 : ℝ)
    constructor <;> linarith
  have hprod_abs : |(cY - (934 / 10000 : ℝ)) * (vecQuad pauliY u).re| ≤
      (8 / 10000 : ℝ) * (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re := by
    rw [abs_mul]
    exact mul_le_mul hcY_diff hY_abs_le (abs_nonneg _) (by norm_num)
  have hprod_le : (cY - (934 / 10000 : ℝ)) * (vecQuad pauliY u).re ≤
      (8 / 10000 : ℝ) * (vecQuad (1 : Matrix (Fin 2) (Fin 2) ℂ) u).re :=
    le_trans (le_abs_self _) hprod_abs
  have hc0_le := (hcts_coord 0).2
  have hc1_le := (hcts_coord 1).2
  rw [hH_cts_quad]
  linarith [hint_total_ge, hval_term0, hterm12_split, hc0_le, hc1_le, hWu_tsum, hprod_le]

/-- Scaled completing-the-square lower bound `M_cts ≼ₗ circleM`! -/
theorem M_cts_le_circleM : M_cts ≼ₗ circleM := by
  refine ⟨isPD_circleM.1.sub isPD_M_cts.1, fun v => ?_⟩
  rw [vecQuad_sub, Complex.sub_re, sub_nonneg]
  have h1 : (vecQuad M_cts v).re = (1 / Real.sqrt 2 : ℝ) * (vecQuad H_cts v).re := by
    have him := vecQuad_im_zero_of_hermitian isPD_H_cts.1 v
    unfold M_cts vecQuad at him ⊢
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  have h2 : (vecQuad circleM v).re = (1 / Real.sqrt 2 : ℝ) * (vecQuad circleH v).re := by
    have him := vecQuad_im_zero_of_hermitian isPD_circleH.1 v
    unfold circleM vecQuad at him ⊢
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
  rw [h1, h2]
  have hle : (vecQuad H_cts v).re ≤ (vecQuad circleH v).re := by
    have h := H_cts_le_circleH.2 v
    rw [vecQuad_sub, Complex.sub_re] at h
    linarith
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **Explicit Rational Certificate Tensor Domination Theorem**:
    `M_cts^{⊗ n} ≼ₗ (P_alt^{⊗ n} + Q_alt^{⊗ n})^{1/2}` for EVERY `n : ℕ`! -/
theorem M_cts_tensorPow_le_sqrt_altSum (n : ℕ) :
    matTensorPow M_cts n ≼ₗ matPow (isPD_altSum n).1 (1 / 2) :=
  (loewner_matTensorPow isPD_M_cts.isPSD M_cts_le_circleM n).trans
    (circleM_tensorPow_le_sqrt_altSum n)

end QuantumCritical


