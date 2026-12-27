import Differential
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
namespace LieMemory
open MeasureTheory Metric Filter
open scoped ENNReal
variable {p e : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x₀ : Coordinates p} {δ c τ D r : ℝ}
    {μ : Measure (Coordinates p)} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def SeparatedOn (B : ℝ → Coordinates p → F) (x₀ : Coordinates p) (δ c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ δ → ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
    c * t * dist x y ≤ dist (B t x) (B t y)

theorem tangent_separation [FiniteDimensional ℝ F] {Y : Fin p → F}
    (li : LinearIndependent ℝ Y) {f : ℝ → Coordinates p → F}
    (reg : RegularAt f x₀ (tangent Y)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ σ : F, SeparatedOn (movingPoint σ f) x₀ δ c := by
  obtain ⟨δ,c,hδ,hc,h⟩ := local_separation (tangent_injective li) reg
  exact ⟨δ,c,hδ,hc,fun σ t a b x hx y hy => h t a b x hx y hy σ⟩

omit [NormedSpace ℝ F] [IsProbabilityMeasure μ] in
theorem fiber_measure {B : ℝ → Coordinates p → F} (sep : SeparatedOn B x₀ δ c)
    (hc : 0 < c) (ht : 0 < τ) (hw : 2*τ ≤ δ) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (density : μ ≤ ENNReal.ofReal D • volume)
    (cover : ∀ᵐ x ∂μ, x ∈ closedBall x₀ δ) {t : ℝ} (time : t ∈ Set.Icc τ (2*τ))
    (s : Set (Coordinates p)) (z : F) (close : ∀ x ∈ s, dist (B t x) z ≤ r) :
    μ s ≤ ENNReal.ofReal (D * (4*r/(c*τ))^p) := by
  have small := measure_mono_ae (μ := μ) (s := s) (t := s ∩ closedBall x₀ δ)
    (by filter_upwards [cover] with x hx using fun hs => ⟨hs,hx⟩)
  refine small.trans ?_
  rcases (s ∩ closedBall x₀ δ).eq_empty_or_nonempty with empty | ⟨y,sy,hy⟩
  · simp [empty]
  have sub : s ∩ closedBall x₀ δ ⊆ closedBall y (2*r/(c*τ)) := by
    rintro x ⟨sx,hx⟩
    rw [mem_closedBall,le_div_iff₀ (by positivity),mul_comm]
    calc
      _ ≤ c*t*dist x y := by gcongr; exact time.1
      _ ≤ dist (B t x) (B t y) := sep t (ht.trans_le time.1) (time.2.trans hw) x hx y hy
      _ ≤ 2*r := by linarith [dist_triangle_right (B t x) (B t y) z,close x sx,close y sy]
  refine (measure_mono sub).trans ((density _).trans ?_)
  rw [smul_apply,smul_eq_mul,Real.volume_pi_closedBall y (by positivity),
    Fintype.card_fin,ENNReal.ofReal_mul hD]
  rw [show 2*(2*r/(c*τ)) = 4*r/(c*τ) by ring]

omit [NormedSpace ℝ F] in
theorem moving_measure {B : ℝ → Coordinates p → F} (sep : SeparatedOn B x₀ δ c)
    (hc : 0 < c) (ht : 0 < τ) (hw : 2*τ ≤ δ) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (density : μ ≤ ENNReal.ofReal D • volume)
    (cover : ∀ᵐ x ∂μ, x ∈ closedBall x₀ δ)
    (time : ∀ᵐ t ∂ν, t ∈ Set.Icc τ (2*τ))
    (s : Set (ℝ × Coordinates p)) (hs : MeasurableSet s)
    (z : F) (close : ∀ u ∈ s, dist (B u.1 u.2) z ≤ r) :
    (ν.prod μ).real s ≤ D * (4*r/(c*τ))^p := by
  have a : ν.prod μ s ≤ ENNReal.ofReal (D * (4*r/(c*τ))^p) := by
    rw [Measure.prod_apply hs]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (D * (4*r/(c*τ))^p) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [time] with t h
        exact fiber_measure sep hc ht hw hr hD density cover h _ z (fun x hx => close (t,x) hx)
      _ = _ := by simp
  simpa only [measureReal_def,ENNReal.toReal_ofReal (show 0 ≤ D * (4*r/(c*τ))^p by positivity)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top a

theorem scaling_bound {m : ℕ} {A b q : ℝ}
    (hc : 0 < c) (ht : 0 < τ) (hq : 0 < q) (hb : 0 < b)
    (hD : 0 ≤ D) (radius : m * r^2 ≤ A^2 * b) (window : q ≤ τ * b) :
    D * (4*r/(c*τ))^(2*e) * (m:ℝ)^e ≤
      (D * (4*A/(c*q))^(2*e)) * b^(3*e) := by
  have base : (4*r/(c*τ))^2 * m ≤ (4*A/(c*q))^2 * b^3 := by
    rw [div_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = 16 * c^2 * (m * r^2) * q^2 := by ring
      _ ≤ 16 * c^2 * (A^2 * b) * (τ*b)^2 := by gcongr
      _ = _ := by ring
  rw [pow_mul,pow_mul,pow_mul,mul_assoc,mul_assoc D,← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base _) hD

end LieMemory
