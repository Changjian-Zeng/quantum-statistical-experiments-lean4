import SamplingBox
noncomputable section
namespace LieMemory
open MeasureTheory Matrix Metric BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
variable {d n m e k : ℕ} {A D q δ C c Δ : ℝ}
  {ι ο α : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  [Fintype α] [DecidableEq α] {B : ℝ → Coordinates (2*e) → Space d}
  {x₀ : Coordinates (2*e)} {Φ : CPTPMap ι ο}

section
open scoped Matrix.Norms.L2Operator

def Motion.boundary (L : Motion Φ e) (W : Sample e → Matrix ι ι ℂ) (z : Sample e) :=
  1 - ∑ j, (((L.U z)ᴴ * Φ.kraus j * W z) * (Φ.kraus j * CFC.sqrt L.R)ᴴ).trace.re

end

open scoped Matrix.Norms.Frobenius

structure StripControl (J : SampleRegion n m e B x₀ δ A D q) (L : Motion Φ e)
    (Δ : ℝ) where
  μ : Measure (Coordinates (2*e))
  b : ℝ
  mass : 0 < b
  sampling : J.μ ≤ ENNReal.ofReal b⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix ι ι ℂ
  u : Coordinates (2*e) → ℝ → ℝ
  v : Coordinates (2*e) → ℝ
  factor : ∀ᵐ y ∂μ, ∀ t, W (t,y) * (W (t,y))ᴴ = L.R
  cont : ∀ᵐ y ∂μ, Continuous (fun t => L.boundary W (t,y))
  origin : ∀ᵐ y ∂μ, u y 0 = 0
  deriv : ∀ᵐ y ∂μ, HasDerivAt (u y) (v y) 0
  compare : ∀ᵐ y ∂μ, LeftComparison (fun t => L.boundary W (t,y)) (u y)
  integrable : Integrable v μ
  average : (∫ y, v y ∂μ) ≤ Δ/2
  delay : 16 * kernelSize * J.τ * Δ ≤ b

variable {J : SampleRegion n m e B x₀ δ A D q} {L : Motion Φ e}
    (N : ReadoutData d k) (M : WordMeasurement k m ο)

theorem StripControl.loss (P : StripControl J L Δ) :
    (∫ z, (J.rotate N M L).loss z ∂(J.ν.prod J.μ)) ≤ 1/16 := by
  have data : ∀ᵐ y ∂P.μ, StripData (J.rotate N M L) P.W (P.u y) (P.v y) y := by
    filter_upwards [P.factor,P.cont,P.origin,P.deriv,P.compare] with y a h i j g
    exact ⟨a,h,i,j,g⟩
  refine (Rotation.poisson_loss L.measurable P.mass P.sampling P.time P.uniform
    data P.integrable P.average).trans ?_
  change kernelSize * J.τ * Δ / P.b ≤ 1/16
  rw [div_le_iff₀ P.mass]
  linarith [P.delay]

theorem SampleRegion.channel_output :
    (J.rotate N M L).image = Φ.apply L.R := rfl

structure ResolutionScale (J : SampleRegion n m e B x₀ δ A D q) (N : ReadoutData d k)
    (C c : ℝ) : Prop where
  samples : 0 < m
  nonneg : 0 ≤ C
  spread : 2 * (16 * (C + 1) + |Real.log (2 * (k:ℝ))|) *
    (((n-m:ℕ):ℝ)+1) * (decodeSize N.F + 1)^2 ≤ m * J.radius^2
  separated : SeparatedOn B x₀ δ c
  slope : 0 < c
  density : 0 ≤ D
  delay : 0 < q

theorem assemble_rank (P : StripControl J L Δ) (scale : ResolutionScale J N C c)
    {T : Matrix ο ο ℂ} (hT : IsFaithfulState T) (cal : (J.recover N M L).Calibrated T)
    (entropy : traceEntropy (Φ.apply L.R) T ≤ C * (((n-m:ℕ):ℝ)+1))
    {r : ℕ} (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  have ok := (J.recover N M L).trace_accurate scale.samples scale.nonneg L.measurable
    hT cal entropy scale.spread (P.loss N M)
  exact (((J.rotate N M L).recorded ok).toProjected scale.separated scale.slope
    scale.density scale.delay).lower hr

end LieMemory
