import AcceptanceBound
import Mathlib.MeasureTheory.Measure.WithDensity
noncomputable section
namespace LieMemory
open MeasureTheory
variable {e : ℕ} {b τ : ℝ}
    {μ ν : Measure (Coordinates (2*e))} {η : Measure ℝ}

def edgeLaw (μ : Measure (Coordinates (2*e))) :=
  (volume.restrict (Set.Icc (-1:ℝ) 1)).prod μ

def reweight (f : Sample e → ℝ) (z : Sample e) := f z / z.1^2

theorem window_domination [IsProbabilityMeasure μ]
    (ht : 0 < τ)
    (hx : ν ≤ ENNReal.ofReal b⁻¹ • μ)
    (hy : η ≤ ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc (-1:ℝ) 1)) :
    η.prod ν ≤ ENNReal.ofReal (τ⁻¹ * b⁻¹) • edgeLaw μ := by
  have h := Measure.prod_mono hy hx
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ τ⁻¹)] at h
  exact h

theorem scale_measure_mono {Ω : Type} [MeasurableSpace Ω] {ξ ζ : Measure Ω}
    (h : ξ ≤ ζ) (c : ENNReal) : c • ξ ≤ c • ζ := by
  intro s
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (h s) _

theorem window_restrict {η : Measure ℝ} (ht : 0 < τ) (h2 : 2*τ ≤ 1)
    (law : η = ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc τ (2*τ))) :
    η ≤ ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc (-1:ℝ) 1) := by
  rw [law]
  exact scale_measure_mono (Measure.restrict_mono
    (Set.Icc_subset_Icc (by linarith) h2) le_rfl) _

theorem restrict_box (s : Set (Coordinates (2*e)))
    (law : ν = ENNReal.ofReal b⁻¹ • μ.restrict s) :
    ν ≤ ENNReal.ofReal b⁻¹ • μ := by
  rw [law]
  exact scale_measure_mono Measure.restrict_le_self _

theorem strip_transfer {Ω : Type} [MeasurableSpace Ω] {ξ ζ : Measure Ω}
    {f g : Ω → ℝ} {a w C : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (mass : ξ ≤ ENNReal.ofReal a • ζ) (hf : Integrable f ξ) (hg : Integrable g ζ)
    (nonneg : ∀ z, 0 ≤ g z) (cmp : ∀ᵐ z ∂ξ, f z ≤ w * g z)
    (bound : (∫ z, g z ∂ζ) ≤ C) :
    (∫ z, f z ∂ξ) ≤ w * (a * C) := by
  have gi : Integrable g (ENNReal.ofReal a • ζ) := hg.smul_measure ENNReal.ofReal_ne_top
  have a1 := integral_mono_ae hf ((gi.mono_measure mass).const_mul w) cmp
  have a2 := integral_mono_measure mass (Filter.Eventually.of_forall nonneg) gi
  rw [integral_const_mul] at a1
  rw [integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul] at a2
  exact a1.trans (mul_le_mul_of_nonneg_left (a2.trans
    (mul_le_mul_of_nonneg_left bound ha)) hw)

theorem window_transfer [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Sample e → ℝ} {C Δ : ℝ} (ht : 0 < τ) (hb : 0 < b)
    (hx : ν ≤ ENNReal.ofReal b⁻¹ • μ)
    (hy : η ≤ ENNReal.ofReal τ⁻¹ • volume.restrict (Set.Icc (-1:ℝ) 1))
    (win : ∀ᵐ t ∂η, t ∈ Set.Icc τ (2*τ))
    (hf : Integrable f (η.prod ν)) (hg : Integrable (reweight g) (edgeLaw μ))
    (nonneg : ∀ z, 0 ≤ g z) (cmp : ∀ z, f z ≤ g z)
    (bound : (∫ z, reweight g z ∂edgeLaw μ) ≤ C * Δ) :
    (∫ z, f z ∂(η.prod ν)) ≤ 4 * C * τ * Δ / b := by
  have h : ∀ᵐ z ∂(η.prod ν), f z ≤ (2*τ)^2 * reweight g z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae win] with z hz
    have hz' : 0 < z.1 := ht.trans_le hz.1
    refine (cmp z).trans ?_
    rw [reweight,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (g z)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hz.2]) (nonneg z)
  refine (strip_transfer (by positivity) (by positivity) (window_domination ht hx hy)
    hf hg (fun z => div_nonneg (nonneg z) (sq_nonneg _)) h bound).trans_eq ?_
  field_simp
  ring

end LieMemory
