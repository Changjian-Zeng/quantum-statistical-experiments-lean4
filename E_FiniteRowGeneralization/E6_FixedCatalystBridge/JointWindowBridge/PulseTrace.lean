import RimEnergy
import EndControl

set_option maxHeartbeats 1600000

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} (S : Rotation Φ n m e B x₀ δ A D q)


/-- The sum over all branches uses only preservation of the input trace. -/
theorem Rotation.edge_mass {W : Sample e → Matrix ι ι ℂ} {z : Sample e}
    (right : (W z * (W z)ᴴ).trace = 1) :
    S.edgeDistance W z = 2 * S.defect W z := by
  have h : S.U z * (S.U z)ᴴ = 1 := mul_eq_one_comm.mp (S.unit z)
  have he : ∑ j, (S.edge W z j * (S.edge W z j)ᴴ).trace.re = 1 := by
    simp_rw [square_trace]
    change branchEnergy Φ (fun j => (S.U z)ᴴ * Φ.kraus j * W z) = 1
    rw [rim_energy,conjTranspose_conjTranspose,trace_mul_comm,← Matrix.mul_assoc,
      h,Matrix.one_mul,Φ.apply_trace,right,Complex.one_re]
  simp only [edgeDistance,defect,difference_square,S.origin_square,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have ht : ∑ j, (S.base j).trace.re = 1 := S.total
  rw [he,ht]
  ring

structure TraceStripData (W : Sample e → Matrix ι ι ℂ)
    (u : ℝ → ℝ) (a : ℝ) (y : Coordinates (2*e)) : Prop where
  factor : ∀ t, (W (t,y) * (W (t,y))ᴴ).trace = 1
  cont : Continuous (fun t => S.defect W (t,y))
  origin : u 0 = 0
  deriv : HasDerivAt u a 0
  compare : LeftComparison (fun t => S.defect W (t,y)) u

variable {S} {W : Sample e → Matrix ι ι ℂ} {u : ℝ → ℝ}
  {a : ℝ} {y : Coordinates (2*e)}

theorem TraceStripData.nonnegative (h : TraceStripData S W u a y) (t : ℝ) :
    0 ≤ S.defect W (t,y) := by
  have b : 0 ≤ S.edgeDistance W (t,y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [S.edge_mass (h.factor t)] at b
  linarith

theorem TraceStripData.average (h : TraceStripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ))) :
    (∫ t, S.defect W (t,y) ∂S.test.ν) ≤ kernelSize * S.test.τ * a :=
  normalized_left h.cont h.nonnegative h.compare S.test.positive ht h.origin h.deriv law

theorem TraceStripData.slope_nonnegative (h : TraceStripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ))) :
    0 ≤ a := by
  have h1 := (integral_nonneg h.nonnegative).trans (h.average ht law)
  exact nonneg_of_mul_nonneg_right h1 (mul_pos kernelSize_positive S.test.positive)

theorem TraceStripData.loss_average (h : TraceStripData S W u a y) (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (hi : Integrable (fun t => S.loss (t,y)) S.test.ν) :
    (∫ t, S.loss (t,y) ∂S.test.ν) ≤ 2 * (kernelSize * S.test.τ) * a := by
  have hg : Integrable (fun t => S.defect W (t,y)) S.test.ν := by
    rw [law]
    exact h.cont.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  have b := integral_mono hi (hg.const_mul 2) (fun t =>
    (S.pointwise W (t,y)).trans_eq (S.edge_mass (h.factor t)))
  rw [integral_const_mul] at b
  rw [mul_assoc 2]
  exact b.trans (mul_le_mul_of_nonneg_left (h.average ht law) (by norm_num))

variable {μ : Measure (Coordinates (2*e))}
  {U : Coordinates (2*e) → ℝ → ℝ} {V : Coordinates (2*e) → ℝ} {b Δ : ℝ}

theorem Rotation.mass_poisson_loss (meas : StronglyMeasurable S.U)
    (hb : 0 < b) (hx : S.test.μ ≤ ENNReal.ofReal b⁻¹ • μ)
    (ht : 2*S.test.τ ≤ 1)
    (law : S.test.ν = ENNReal.ofReal S.test.τ⁻¹ •
      volume.restrict (Set.Icc S.test.τ (2*S.test.τ)))
    (data : ∀ᵐ y ∂μ, TraceStripData S W (U y) (V y) y)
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
  have localData : ∀ᵐ y ∂S.test.μ, TraceStripData S W (U y) (V y) y :=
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

end LieMemory
end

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
theorem Reconstruction.mass_origin_rank {T : Matrix ο ο ℂ} {c : ℝ}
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
    (data : ∀ᵐ y ∂μ, TraceStripData S W (U y) (V T y) y)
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
  have low := Rotation.mass_poisson_loss meas hb hx window law data hi avg.le
  have ok := R.test_accurate hm hC meas ht cal tests delta scale (low.trans (by
    rw [div_le_iff₀ hb]
    linarith))
  exact ((S.recorded ok).toProjected sep hc hD hq).lower rank

theorem Reconstruction.mass_trace_rank {T : Matrix ο ο ℂ} {c : ℝ}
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
    (data : ∀ᵐ y ∂μ, TraceStripData S W (U y) (V T y) y)
    (hi : Integrable (V T) μ)
    (delay : 16 * kernelSize * S.test.τ * Δ ≤ b)
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (sep : orbitSeparation B x₀ δ c) (hc : 0 < c) (hD : 0 ≤ D) (hq : 0 < q)
    {k : ℕ} (rank : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  refine R.mass_origin_rank hm hC meas ht cal inward ?_ delta hb hx window law data hi delay
    scale sep hc hD hq rank
  intro Y hy
  rw [← total]
  exact averaged_trace Φ S.inputRoot S.R S.root_square Y T M L (G Y) (V Y)
    (step Y hy) (pair Y hy) finite

end LieMemory
end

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
structure TraceOriginData (J : SampleRegion n m e B x₀ δ A D q) (F : Motion Φ e)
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
  factor : ∀ᵐ y ∂μ, ∀ t, (W (t,y) * (W (t,y))ᴴ).trace = 1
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

theorem mass_tested_rank (N : ReadoutData d k) (E : WordMeasurement k m ο)
    {F : Motion Φ e} {T : Matrix ο ο ℂ} (P : TraceOriginData J F T Δ)
    (scale : ResolutionScale J N C c) (ht : IsFaithfulState T)
    (cal : (J.recover N E F).Calibrated T)
    (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1)) (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let _ := P.prob
  have data : ∀ᵐ y ∂P.μ, TraceStripData (J.rotate N E F) P.W (P.u T y) (P.v T y) y := by
    filter_upwards [P.factor,P.cont,P.origin T ht,P.deriv T ht,P.compare] with y a h i j g
    exact ⟨a,h,i,j,g⟩
  refine (J.recover N E F).mass_trace_rank (V := P.v) scale.samples scale.nonneg
    F.measurable ht cal ?_ P.M P.L P.G P.step P.pair P.finite P.total delta
    P.mass P.sampling P.time P.uniform data P.integrable P.delay scale.spread
    scale.separated scale.slope scale.density scale.delay hr
  intro Y hy
  filter_upwards [P.deriv Y hy,P.origin Y hy,P.inward Y hy] with y h i j
  exact ⟨P.u Y y,h,i,j⟩

theorem mass_tested_assisted {Φ : CPTPMap ι (Word d m × α)} {L : Motion Φ e}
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
    (P : TraceOriginData J L (tensorPowerMat ρ m ⊗ₖ ω) Δ) (delta : Δ ≤ C * (((n-m:ℕ):ℝ)+1))
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let M := N.assisted m α
  have cal := (J.recover N M L).calibrate_assisted (J.labels N M L)
    hω.isQuantumState unit orbit fix factor
  exact mass_tested_rank N M P scale (tensor_reference hρ hω) cal delta hr

end LieMemory
end

noncomputable section
namespace LieMemory
open Matrix NormedSpace MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology
variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  {d n m e : ℕ} {A D q δ Δ : ℝ}
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {Φ : CPTPMap ι ο} {R : Matrix ι ι ℂ} {Y : Matrix ο ο ℂ}

section
open scoped Matrix.Norms.L2Operator

structure TraceExpansionInput (J : SampleRegion n m e B x₀ δ A D q) (F : Motion Φ e)
    (T : Matrix ο ο ℂ) (Δ : ℝ) where
  μ : Measure (Coordinates (2*e))
  prob : IsProbabilityMeasure μ
  b : ℝ
  mass : 0 < b
  sampling : J.μ ≤ ENNReal.ofReal b⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix ι ι ℂ
  factor : ∀ᵐ y ∂μ, ∀ t, (W (t,y) * (W (t,y))ᴴ).trace = 1
  cont : ∀ᵐ y ∂μ, Continuous (fun t => F.boundary W (t,y))
  faithful : IsFaithfulState F.R
  M : Coordinates (2*e) → ℝ → Matrix ο ο ℂ
  L : Coordinates (2*e) → ℝ → Matrix ι ι ℂ
  regular : ∀ᵐ y ∂μ, M y 0 = 1 ∧ L y 0 = 1 ∧
    DifferentiableAt ℝ (M y) 0 ∧ DifferentiableAt ℝ (L y) 0
  contract : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, ∀ᶠ x in 𝓝[>] (0:ℝ),
    branchEnergy Φ (branchVector Φ F.R Y (M y) (L y) x) ≤ 1
  compare : ∀ᵐ y ∂μ, LeftComparison (fun t => F.boundary W (t,y))
    (stripLoss Φ F.R T (M y) (L y))
  delay : 16 * kernelSize * J.τ * Δ ≤ b
  finite : Integrable (traceDeficit Φ F.R T (twiceAtZero ∘ M) (twiceAtZero ∘ L)) μ
  total : (∫ y, traceDeficit Φ F.R T (twiceAtZero ∘ M) (twiceAtZero ∘ L) y ∂μ) = Δ

variable {J : SampleRegion n m e B x₀ δ A D q} {F : Motion Φ e} {T : Matrix ο ο ℂ}

theorem TraceExpansionInput.integrable (P : TraceExpansionInput J F T Δ) :
    Integrable (fun y => deriv (stripLoss Φ F.R T (P.M y) (P.L y)) 0) P.μ := by
  refine (P.finite.const_mul (1/2:ℝ)).congr ?_
  filter_upwards [P.regular] with y hy
  obtain ⟨hm,hl,dm,dl⟩ := hy
  have h := loss_pair Φ T P.faithful hm hl dm dl
  rw [trace_difference Φ _ _ (root_product P.faithful) T T _ _ _
    (branch_step Φ T P.faithful hm hl dm dl),sub_self,
    show evaluation (Φ.apply F.R) 0 = 0 by simp [evaluation]] at h
  simp only [traceDeficit,Function.comp_apply]
  linarith

def TraceExpansionInput.toOrigin (P : TraceExpansionInput J F T Δ) : TraceOriginData J F T Δ where
  μ := P.μ
  prob := P.prob
  b := P.b
  mass := P.mass
  sampling := P.sampling
  time := P.time
  uniform := P.uniform
  W := P.W
  u Y y := stripLoss Φ F.R Y (P.M y) (P.L y)
  v Y y := deriv (stripLoss Φ F.R Y (P.M y) (P.L y)) 0
  factor := P.factor
  cont := P.cont
  origin := by
    intro Y _
    filter_upwards [P.regular] with y hy
    exact loss_zero Φ Y P.faithful hy.1 hy.2.1
  deriv := by
    intro Y _
    filter_upwards [P.regular] with y hy
    obtain ⟨hm,hl,dm,dl⟩ := hy
    exact (loss_derivative Φ Y P.faithful hm hl dm dl).differentiableAt.hasDerivAt
  inward := by
    intro Y hY
    filter_upwards [P.contract Y hY] with y hy
    exact hy.mono fun x hx => loss_inward P.faithful hx
  compare := P.compare
  integrable := P.integrable
  delay := P.delay
  M := twiceAtZero ∘ P.M
  L := twiceAtZero ∘ P.L
  G Y y := branchGradient Φ F.R Y (P.M y) (P.L y)
  step := by
    intro Y _
    filter_upwards [P.regular] with y hy
    obtain ⟨hm,hl,dm,dl⟩ := hy
    exact branch_step Φ Y P.faithful hm hl dm dl
  pair := by
    intro Y _
    filter_upwards [P.regular] with y hy
    obtain ⟨hm,hl,dm,dl⟩ := hy
    exact loss_pair Φ Y P.faithful hm hl dm dl
  finite := P.finite
  total := P.total

end
end LieMemory
end
