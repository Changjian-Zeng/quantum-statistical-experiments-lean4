import RangeLoss
import StripEnergy

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d n m e : ℕ} {A D q δ c : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

theorem Rotation.energy_loss {μ : Measure (Coordinates (2*e))} [IsProbabilityMeasure μ]
    {W : Sample e → Matrix ι ι ℂ} {b H Δ : ℝ}
    (meas : StronglyMeasurable S.U)
    (hb : 0 < b) (hx : S.test.μ ≤ ENNReal.ofReal b⁻¹ • μ)
    (hy : S.test.ν ≤ ENNReal.ofReal S.test.τ⁻¹ • volume.restrict (Set.Icc (-1:ℝ) 1))
    (hi : Integrable (reweight (S.edgeDistance W)) (edgeLaw μ))
    (energy : (∫ z, reweight (S.edgeDistance W) z ∂edgeLaw μ) ≤ H * Δ) :
    (∫ z, S.loss z ∂S.law) ≤ 4 * H * S.test.τ * Δ / b := by
  let _ := S.test.parameterLaw
  exact window_transfer S.test.positive hb hx hy S.test.window (S.loss_integrable meas)
    hi (fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _) (S.pointwise W) energy

theorem Rotation.box_loss {μ : Measure (Coordinates (2*e))} [IsProbabilityMeasure μ]
    {W : Sample e → Matrix ι ι ℂ} {H Δ : ℝ}
    (meas : StronglyMeasurable S.U)
    (s : Set (Coordinates (2*e))) (hs : 0 < μ.real s)
    (hx : S.test.μ = ENNReal.ofReal (μ.real s)⁻¹ • μ.restrict s)
    (ht : 2*S.test.τ ≤ 1)
    (hy : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (hi : Integrable (reweight (S.edgeDistance W)) (edgeLaw μ))
    (energy : (∫ z, reweight (S.edgeDistance W) z ∂edgeLaw μ) ≤ H * Δ)
    (delay : 64 * H * S.test.τ * Δ ≤ μ.real s) :
    (∫ z, S.loss z ∂S.law) ≤ 1 / 16 := by
  refine (S.energy_loss meas hs (restrict_box s hx)
    (window_restrict S.test.positive ht hy) hi energy).trans ?_
  rw [div_le_iff₀ hs]
  linarith

variable {S} (R : Reconstruction S)

theorem Reconstruction.energy_rank {μ : Measure (Coordinates (2*e))} [IsProbabilityMeasure μ]
    {W : Sample e → Matrix ι ι ℂ} {C H Δ : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C)
    (meas : StronglyMeasurable S.U)
    (s : Set (Coordinates (2*e))) (hs : 0 < μ.real s)
    (hx : S.test.μ = ENNReal.ofReal (μ.real s)⁻¹ • μ.restrict s)
    (ht : 2*S.test.τ ≤ 1)
    (hy : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (hi : Integrable (reweight (S.edgeDistance W)) (edgeLaw μ))
    (energy : (∫ z, reweight (S.edgeDistance W) z ∂edgeLaw μ) ≤ H * Δ)
    (delay : 64 * H * S.test.τ * Δ ≤ μ.real s)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (avg : (∫ z, R.entropy z ∂S.law) ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (sep : SeparatedOn B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    {k : ℕ} (rank : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  have low := S.box_loss meas s hs hx ht hy hi energy delay
  have ok := R.linear_entropy hm hC meas dom finite avg scale low
  exact ((S.recorded ok).toProjected sep hc hD hq).lower rank

end LieMemory
