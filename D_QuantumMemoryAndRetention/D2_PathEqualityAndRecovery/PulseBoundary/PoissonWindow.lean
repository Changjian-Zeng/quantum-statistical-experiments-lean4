import LeftAverage

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)

structure StripData (W : Sample e → Matrix ι ι ℂ)
    (u : ℝ → ℝ) (a : ℝ) (y : Coordinates (2*e)) : Prop where
  factor : ∀ t, W (t,y) * (W (t,y))ᴴ = S.R
  cont : Continuous (fun t => S.defect W (t,y))
  origin : u 0 = 0
  deriv : HasDerivAt u a 0
  compare : LeftComparison (fun t => S.defect W (t,y)) u

variable {S} {W : Sample e → Matrix ι ι ℂ} {u : ℝ → ℝ}
  {a : ℝ} {y : Coordinates (2*e)}

theorem StripData.nonnegative (h : StripData S W u a y) (t : ℝ) :
    0 ≤ S.defect W (t,y) := by
  have b : 0 ≤ S.edgeDistance W (t,y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [S.edge_identity (h.factor t)] at b
  linarith

theorem StripData.average (h : StripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ))) :
    (∫ t, S.defect W (t,y) ∂S.test.ν) ≤ kernelSize * S.test.τ * a :=
  normalized_left h.cont h.nonnegative h.compare S.test.positive ht h.origin h.deriv law

theorem StripData.slope_nonnegative (h : StripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ))) :
    0 ≤ a := by
  have h1 := (integral_nonneg h.nonnegative).trans (h.average ht law)
  exact nonneg_of_mul_nonneg_right h1 (mul_pos kernelSize_positive S.test.positive)

theorem StripData.loss_average (h : StripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (hi : Integrable (fun t => S.loss (t,y)) S.test.ν) :
    (∫ t, S.loss (t,y) ∂S.test.ν) ≤ 2 * (kernelSize * S.test.τ) * a := by
  have hg : Integrable (fun t => S.defect W (t,y)) S.test.ν := by
    rw [law]
    exact h.cont.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  have b := integral_mono hi (hg.const_mul 2) (fun t =>
    (S.pointwise W (t,y)).trans_eq (S.edge_identity (h.factor t)))
  rw [integral_const_mul] at b
  rw [mul_assoc 2]
  exact b.trans (mul_le_mul_of_nonneg_left (h.average ht law) (by norm_num))

variable {μ : Measure (Coordinates (2*e))}
  {U : Coordinates (2*e) → ℝ → ℝ} {V : Coordinates (2*e) → ℝ} {b Δ : ℝ}

theorem Rotation.poisson_loss (meas : StronglyMeasurable S.U)
    (hb : 0 < b) (hx : S.test.μ ≤ ENNReal.ofReal b⁻¹ • μ)
    (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (data : ∀ᵐ y ∂μ, StripData S W (U y) (V y) y)
    (finite : Integrable V μ) (avg : (∫ y, V y ∂μ) ≤ Δ/2) :
    (∫ z, S.loss z ∂S.law) ≤ kernelSize * S.test.τ * Δ / b := by
  let _ := S.test.parameterLaw
  let _ := S.test.timeLaw
  have hi : Integrable S.loss (S.test.ν.prod S.test.μ) := S.loss_integrable meas
  have hiV := finite.smul_measure (ENNReal.ofReal_ne_top (r := b⁻¹))
  have pos : 0 ≤ᵐ[ENNReal.ofReal b⁻¹ • μ] V :=
    Measure.ae_smul_measure (data.mono (fun _ h => h.slope_nonnegative ht law)) _
  have b1 := integral_mono_measure hx pos hiV
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at b1
  have localData : ∀ᵐ y ∂S.test.μ, StripData S W (U y) (V y) y :=
    (Measure.ae_smul_measure data (ENNReal.ofReal b⁻¹)).filter_mono (ae_mono hx)
  have cmp := integral_mono_ae hi.integral_prod_right
    ((hiV.mono_measure hx).const_mul (2 * (kernelSize * S.test.τ)))
    (by filter_upwards [localData,hi.prod_left_ae] with y h h' using h.loss_average ht law h')
  rw [integral_const_mul] at cmp
  rw [Rotation.law,integral_prod_symm _ hi]
  have h0 := kernelSize_positive
  have h1 := S.test.positive
  refine cmp.trans ((mul_le_mul_of_nonneg_left
    (b1.trans (mul_le_mul_of_nonneg_left avg (inv_nonneg.mpr hb.le)))
      (by positivity)).trans_eq ?_)
  field_simp

theorem Reconstruction.poisson_accurate (R : Reconstruction S)
    {C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (hb : 0 < b) (hx : S.test.μ ≤ ENNReal.ofReal b⁻¹ • μ)
    (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (data : ∀ᵐ y ∂μ, StripData S W (U y) (V y) y)
    (hi : Integrable V μ) (avg : (∫ y, V y ∂μ) ≤ Δ/2)
    (delay : 16 * kernelSize * S.test.τ * Δ ≤ b)
    (dom : ∀ᵐ z ∂S.law, ∀ i, 0 < S.outcome z i → 0 < R.reference z i)
    (finite : Integrable R.entropy S.law)
    (entropy : (∫ z, R.entropy z ∂S.law) ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2) :
    S.Accurate := by
  apply R.linear_entropy hm hC meas dom finite entropy scale
  refine (Rotation.poisson_loss meas hb hx ht law data hi avg).trans ?_
  rw [div_le_iff₀ hb]
  linarith

end LieMemory
