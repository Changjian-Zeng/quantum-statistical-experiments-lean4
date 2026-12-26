import LogTilt
import MeasuredBound
noncomputable section

namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology

section
open scoped Matrix.Norms.Frobenius
def orbitSeparation {d r : ℕ} (B : ℝ → Coordinates r → Space d)
    (x₀ : Coordinates r) (δ c : ℝ) : Prop := SeparatedOn B x₀ δ c
end

theorem inward_nonnegative {a : ℝ}
    (h : ∃ u : ℝ → ℝ, HasDerivAt u a 0 ∧ u 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ u x) :
    0 ≤ a := by
  obtain ⟨u,hd,hz,hn⟩ := h
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hn,self_mem_nhdsWithin] with x hx hp
  change 0 < x at hp
  simp only [hz,zero_add,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hp.le) hx

open scoped Matrix.Norms.L2Operator

variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]

theorem trace_nonneg_state {X Y : Matrix ι ι ℂ}
    (hx : IsQuantumState X) (hy : IsFaithfulState Y) :
    0 ≤ traceEntropy X Y := by
  have h := measurement_entropy hx.1 hy.1 (N := fun _ : Unit => (1 : Matrix ι ι ℂ))
    (fun _ => zero_le_one) (by simp) (by simp [evaluation,hy.2])
  simpa [discrepancy,evaluation,hx.2,hy.2] using h

def logarithmicTests (X Y : Matrix ι ι ℂ) (Δ : ℝ) : Prop :=
  ∀ T, IsFaithfulState T → evaluation X (cfc Real.log T - cfc Real.log Y) ≤ Δ

theorem entropy_interval {X Y : Matrix ι ι ℂ} {Δ : ℝ}
    (hx : IsQuantumState X) (hy : IsFaithfulState Y)
    (test : logarithmicTests X Y Δ) :
    0 ≤ traceEntropy X Y ∧ traceEntropy X Y ≤ Δ :=
  ⟨trace_nonneg_state hx hy, log_test_bound (S := Y) hx test⟩

variable {d n m e : ℕ} {A D q δ : ℝ}
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} {S : Rotation Φ n m e B x₀ δ A D q}
  (R : Reconstruction S)

theorem Reconstruction.test_accurate {T : Matrix ο ο ℂ} {C Δ : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (ht : IsFaithfulState T) (cal : R.Calibrated T)
    (test : logarithmicTests S.image T Δ)
    (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate :=
  R.trace_accurate hm hC meas ht cal
    ((entropy_interval S.image_state ht test).2.trans delta) scale low

variable {μ : Measure (Coordinates (2*e))}
  {W : Sample e → Matrix ι ι ℂ} {U : Coordinates (2*e) → ℝ → ℝ}
  {V : Matrix ο ο ℂ → Coordinates (2*e) → ℝ} {b Δ C : ℝ}

/-- The right side of the averaged origin derivative identity is the
deficit less a logarithmic test. Its value at the reference also controls
the integral of the slope in the window comparison. -/
theorem averaged_origin {X T : Matrix ο ο ℂ} (ht : IsFaithfulState T)
    (positive : ∀ Y, IsFaithfulState Y → 0 ≤ᵐ[μ] V Y)
    (identity : ∀ Y, IsFaithfulState Y →
      2 * (∫ y, V Y y ∂μ) = Δ - evaluation X (cfc Real.log Y - cfc Real.log T)) :
    logarithmicTests X T Δ ∧ (∫ y, V T y ∂μ) = Δ/2 := by
  constructor
  · intro Y hy
    apply sub_nonneg.mp
    rw [← identity Y hy]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (integral_nonneg_of_ae (positive Y hy))
  · have h := identity T ht
    simp [evaluation] at h
    linarith

theorem Reconstruction.origin_rank {T : Matrix ο ο ℂ} {c : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (ht : IsFaithfulState T) (cal : R.Calibrated T)
    (inward : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ,
      ∃ u : ℝ → ℝ, HasDerivAt u (V Y y) 0 ∧ u 0 = 0 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ u x)
    (identity : ∀ Y, IsFaithfulState Y →
      2 * (∫ y, V Y y ∂μ) = Δ - evaluation S.image (cfc Real.log Y - cfc Real.log T))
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
  have positive (Y) (hy : IsFaithfulState Y) : 0 ≤ᵐ[μ] V Y :=
    (inward Y hy).mono fun _ h => inward_nonnegative h
  obtain ⟨tests,avg⟩ := averaged_origin ht positive identity
  have low := Rotation.poisson_loss meas hb hx window law data hi avg.le
  have ok := R.test_accurate hm hC meas ht cal tests delta scale (low.trans (by
    rw [div_le_iff₀ hb]
    linarith))
  exact ((S.recorded ok).toProjected sep hc hD hq).lower rank

end LieMemory
