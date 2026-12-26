import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace QuantumSpectral
open MeasureTheory Filter
open scoped ENNReal Topology

variable {K : Type} [MeasurableSpace K]

def ExactLog (μ : Measure K) (v : K → ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 < v x) ∧ Integrable (fun x => Real.log (v x)) μ ∧
    0 ≤ ∫ x, Real.log (v x) ∂μ

/-- The two integral clauses alone accept the identically zero function because
the real logarithm is totalized. -/
theorem zero_log_obstruction (μ : Measure K) [IsProbabilityMeasure μ] :
    Integrable (fun _ : K => Real.log 0) μ ∧
    (∫ _ : K, Real.log 0 ∂μ) = 0 ∧ ¬ ExactLog μ (fun _ => 0) := by
  refine ⟨integrable_const _, by simp, fun h => ?_⟩
  obtain ⟨_, hx⟩ := h.1.exists
  exact lt_irrefl (0 : ℝ) hx

/-- Subtracting from the first term gives an increasing sequence of nonnegative
functions. Its extended supremum is finite almost everywhere. -/
theorem antitone_integral_minorant (μ : Measure K) {f : ℕ → K → ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (ha : Antitone f) (hn : ∀ n, 0 ≤ ∫ x, f n x ∂μ) :
    ∃ g : K → ℝ, Integrable g μ ∧ 0 ≤ ∫ x, g x ∂μ ∧
      ∀ᵐ x ∂μ, ∀ n, g x ≤ f n x := by
  let d := fun n x => ENNReal.ofReal (f 0 x - f n x)
  let D := fun x => ⨆ n, d n x
  have dm (n) : Measurable (d n) := ((hm 0).sub (hm n)).ennreal_ofReal
  have mono : Monotone d := fun _ _ h x =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (ha h x) _)
  have meas : Measurable D := Measurable.iSup dm
  have upper : ∫⁻ x, D x ∂μ ≤ ENNReal.ofReal (∫ x, f 0 x ∂μ) := by
    unfold D
    rw [lintegral_iSup dm mono]
    refine iSup_le fun n => ?_
    have nn : 0 ≤ᵐ[μ] f 0 - f n := Eventually.of_forall fun x =>
      sub_nonneg.mpr (ha (Nat.zero_le n) x)
    change ∫⁻ x, ENNReal.ofReal ((f 0 - f n) x) ∂μ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi 0).sub (hi n)) nn,
      integral_sub' (hi 0) (hi n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hn n))
  have fin := (upper.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top meas fin
  have int := integrable_toReal_of_lintegral_ne_top meas.aemeasurable fin
  refine ⟨_, (hi 0).sub int, ?_, ?_⟩
  · rw [integral_sub' (hi 0) int, integral_toReal meas.aemeasurable ae]
    have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
    rw [ENNReal.toReal_ofReal (hn 0)] at b
    exact sub_nonneg.mpr b
  filter_upwards [ae] with x hx n
  exact sub_le_comm.mp ((ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
    (show d n x ≤ D x from le_iSup (fun i => d i x) n))

variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K] {v : K → ℝ}

/-- Exponentiating a common minorant gives a positive lower bound which
may depend on the point, outside a null set. -/
theorem log_limit_iff (μ : Measure K) [IsFiniteMeasure μ]
    (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) :
    (∀ δ : ℝ, 0 < δ → 0 ≤ ∫ x, Real.log (v x + δ) ∂μ) ↔ ExactLog μ v := by
  have cont (δ : ℝ) (hd : 0 < δ) : Continuous (fun x => Real.log (v x + δ)) :=
    (hv.add continuous_const).log fun x => (add_pos_of_nonneg_of_pos (hn x) hd).ne'
  have int (δ : ℝ) (hd : 0 < δ) :=
    (cont δ hd).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  constructor
  · intro h
    obtain ⟨u, hu, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    let f := fun n x => Real.log (v x + u n)
    have mono : Antitone f := fun _ n e x =>
      Real.log_le_log (add_pos_of_nonneg_of_pos (hn x) (hp n)) (add_le_add_right (hu.antitone e) _)
    obtain ⟨g, gi, gn, ga⟩ := antitone_integral_minorant μ (f := f)
      (fun n => (cont _ (hp n)).measurable) (fun n => int _ (hp n))
      mono (fun n => h _ (hp n))
    have exp : ∀ᵐ x ∂μ, Real.exp (g x) ≤ v x := by
      filter_upwards [ga] with x hx
      have lim : Tendsto (fun n => v x + u n) atTop (𝓝 (v x)) := by
        simpa using ht.const_add (v x)
      exact ge_of_tendsto lim (Eventually.of_forall fun n =>
        (Real.le_log_iff_exp_le (add_pos_of_nonneg_of_pos (hn x) (hp n))).mp (hx n))
    have pos : ∀ᵐ x ∂μ, 0 < v x := exp.mono fun _ e => (Real.exp_pos _).trans_le e
    have low : g ≤ᵐ[μ] fun x => Real.log (v x) := by
      filter_upwards [pos, exp] with x hx he using (Real.le_log_iff_exp_le hx).mpr he
    have high : (fun x => Real.log (v x)) ≤ᵐ[μ] f 0 :=
      pos.mono fun _ hx => Real.log_le_log hx (le_add_of_nonneg_right (hp 0).le)
    have li := integrable_of_le_of_le hv.measurable.log.aestronglyMeasurable low high gi (int _ (hp 0))
    exact ⟨pos, li, gn.trans (integral_mono_ae gi li low)⟩
  rintro ⟨pos, li, lg⟩ δ hd
  exact lg.trans (integral_mono_ae li (int _ hd)
    (pos.mono fun _ hx => Real.log_le_log hx (le_add_of_nonneg_right hd.le)))

end QuantumSpectral
