import EntropyTransfer
import OriginTrace

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator
variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {d n m e : ℕ} {A D q δ : ℝ}
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} {S : Rotation Φ n m e B x₀ δ A D q}
  {μ : Measure (Coordinates (2*e))}
  {W : Sample e → Matrix ι ι ℂ} {U : Coordinates (2*e) → ℝ → ℝ}
  {V : Matrix ο ο ℂ → Coordinates (2*e) → ℝ} {b Δ C : ℝ}
  (R : Reconstruction S)
theorem Reconstruction.trace_rank {T : Matrix ο ο ℂ} {c : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (ht : IsFaithfulState T) (cal : R.Calibrated T)
    (inward : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ,
      ∃ u : ℝ → ℝ, HasDerivAt u (V Y y) 0 ∧ u 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ u x)
    [IsProbabilityMeasure μ]
    (M : Coordinates (2*e) → Matrix ο ο ℂ) (L : Coordinates (2*e) → Matrix ι ι ℂ)
    (G : Matrix ο ο ℂ → Coordinates (2*e) → Fin Φ.krausLen → Matrix ο ι ℂ)
    (step : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, ∀ j,
      G Y y j = (cfc Real.log Y - M y) * Φ.kraus j * S.inputRoot +
        Φ.kraus j * (L y - cfc Real.log S.R) * S.inputRoot)
    (pair : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ,
      2 * V Y y = -originPair Φ S.inputRoot (G Y y))
    (finite : Integrable (traceDeficit Φ S.R T M L) μ)
    (total : (∫ y, traceDeficit Φ S.R T M L y ∂μ) = Δ)
    (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1))
    (hb : 0 < b) (hx : S.test.μ ≤ ENNReal.ofReal b⁻¹ • μ)
    (window : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (data : ∀ᵐ y ∂μ, StripData S W (U y) (V T y) y)
    (hi : Integrable (V T) μ)
    (delay : 16 * kernelSize * S.test.τ * Δ ≤ b)
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (sep : orbitSeparation B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    {k : ℕ} (rank : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  refine R.origin_rank hm hC meas ht cal inward ?_ delta hb hx window law data hi delay
    scale sep hc hD hq rank
  intro Y hy
  rw [← total]
  exact averaged_trace Φ S.inputRoot S.R S.root_square Y T M L (G Y) (V Y)
    (step Y hy) (pair Y hy) finite

end LieMemory
