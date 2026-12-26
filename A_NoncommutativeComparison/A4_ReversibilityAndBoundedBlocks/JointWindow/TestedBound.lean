import OriginBalance
import AssembledBound

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology Kronecker
variable {d n m e k r : ℕ} {A D q δ C c Δ : ℝ}
  {ι ο α : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype α] [DecidableEq α]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} {J : SampleRegion n m e B x₀ δ A D q} {N : ReadoutData d k}

section
open scoped Matrix.Norms.L2Operator
structure OriginData (J : SampleRegion n m e B x₀ δ A D q) (F : Motion Φ e)
    (T : Matrix ο ο ℂ) (Δ : ℝ) where
  μ : Measure (Coordinates (2*e))
  prob : IsProbabilityMeasure μ
  b : ℝ
  mass : 0 < b
  sampling : J.μ ≤ ENNReal.ofReal b⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix ι ι ℂ
  u : Matrix ο ο ℂ → Coordinates (2*e) → ℝ → ℝ
  v : Matrix ο ο ℂ → Coordinates (2*e) → ℝ
  factor : ∀ᵐ y ∂μ, ∀ t, W (t,y) * (W (t,y))ᴴ = F.R
  cont : ∀ᵐ y ∂μ, Continuous (fun t => F.boundary W (t,y))
  origin : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, u Y y 0 = 0
  deriv : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, HasDerivAt (u Y y) (v Y y) 0
  inward : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ u Y y x
  compare : ∀ᵐ y ∂μ, LeftComparison (fun t => F.boundary W (t,y)) (u T y)
  integrable : Integrable (v T) μ
  delay : 16 * kernelSize * J.τ * Δ ≤ b
  M : Coordinates (2*e) → Matrix ο ο ℂ
  L : Coordinates (2*e) → Matrix ι ι ℂ
  G : Matrix ο ο ℂ → Coordinates (2*e) → Fin Φ.krausLen → Matrix ο ι ℂ
  step : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, ∀ j,
    G Y y j = (cfc Real.log Y - M y) * Φ.kraus j * CFC.sqrt F.R +
      Φ.kraus j * (L y - cfc Real.log F.R) * CFC.sqrt F.R
  pair : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ,
    2 * v Y y = -originPair Φ (CFC.sqrt F.R) (G Y y)
  finite : Integrable (traceDeficit Φ F.R T M L) μ
  total : (∫ y, traceDeficit Φ F.R T M L y ∂μ) = Δ
end

open scoped Matrix.Norms.Frobenius

theorem tested_rank (N : ReadoutData d k) (E : WordMeasurement k m ο)
    {F : Motion Φ e} {T : Matrix ο ο ℂ} (P : OriginData J F T Δ)
    (scale : ResolutionScale J N C c) (ht : IsFaithfulState T)
    (cal : (J.recover N E F).Calibrated T)
    (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1)) (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let _ := P.prob
  have data : ∀ᵐ y ∂P.μ, StripData (J.rotate N E F) P.W (P.u T y) (P.v T y) y := by
    filter_upwards [P.factor,P.cont,P.origin T ht,P.deriv T ht,P.compare] with y a h i j g
    exact ⟨a,h,i,j,g⟩
  refine (J.recover N E F).trace_rank (V := P.v) scale.samples scale.nonneg
    F.measurable ht cal ?_ P.M P.L P.G P.step P.pair P.finite P.total delta
    P.mass P.sampling P.time P.uniform data P.integrable P.delay scale.spread
    scale.separated scale.slope scale.density scale.delay hr
  intro Y hy
  filter_upwards [P.deriv Y hy,P.origin Y hy,P.inward Y hy] with y h i j
  exact ⟨P.u Y y,h,i,j⟩

theorem tested_word {Φ : CPTPMap ι (Word d m)} {L : Motion Φ e}
    (scale : ResolutionScale J N C c)
    {ρ : Space d} {H : Sample e → Space d}
    {Y : Sample e → Matrix (Word d m) (Word d m) ℂ}
    (hρ : IsFaithfulState ρ)
    (orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂J.ν.prod J.μ,
      Y z * tensorPowerMat ρ m * (Y z)ᴴ = tensorPowerMat ρ m)
    (factor : ∀ᵐ z ∂J.ν.prod J.μ, L.U z = tensorPowerMat (H z) m * Y z)
    (P : OriginData J L (tensorPowerMat ρ m) Δ) (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1))
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let M := N.single m
  have cal := (J.recover N M L).calibrate_word (J.labels N M L) orbit fix factor
  exact tested_rank N M P scale (tensorPowerMat_isFaithfulState hρ m) cal delta hr

theorem tested_assisted {Φ : CPTPMap ι (Word d m × α)} {L : Motion Φ e}
    (scale : ResolutionScale J N C c)
    {ρ : Space d} {H : Sample e → Space d} {ω : Matrix α α ℂ}
    {V : Sample e → Matrix α α ℂ}
    {Y : Sample e → Matrix (Word d m × α) (Word d m × α) ℂ}
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (unit : ∀ᵐ z ∂J.ν.prod J.μ, (V z)ᴴ * V z = 1)
    (orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂J.ν.prod J.μ,
      Y z * (tensorPowerMat ρ m ⊗ₖ ω) * (Y z)ᴴ = tensorPowerMat ρ m ⊗ₖ ω)
    (factor : ∀ᵐ z ∂J.ν.prod J.μ, L.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z)
    (P : OriginData J L (tensorPowerMat ρ m ⊗ₖ ω) Δ) (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1))
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let M := N.assisted m α
  have cal := (J.recover N M L).calibrate_assisted (J.labels N M L)
    hω.isQuantumState unit orbit fix factor
  exact tested_rank N M P scale (tensor_reference hρ hω) cal delta hr

end LieMemory

