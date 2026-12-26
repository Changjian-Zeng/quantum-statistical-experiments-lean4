import OrbitAssembly
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option maxHeartbeats 540000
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

theorem power_formula (h : IsFaithfulState R) (a : ℝ) :
    exp (a • cfc Real.log R) = R ^ a := by
  have pos := h.1.isStrictlyPositive
  have hs : ∀ x ∈ spectrum ℝ R, 0 < x :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) R
      h.1.isHermitian).mp pos
  have nz : ∀ x ∈ spectrum ℝ R, x ≠ 0 := fun x hx => (hs x hx).ne'
  have hc : ContinuousOn Real.log (spectrum ℝ R) := by fun_prop
  have ha : IsSelfAdjoint (a • cfc Real.log R) := by
    exact IsSelfAdjoint.smul (show IsSelfAdjoint a from star_trivial a) (cfc_predicate Real.log R)
  rw [CFC.rpow_eq_cfc_real pos.nonneg,← CFC.real_exp_eq_normedSpace_exp ha,
    ← cfc_const_mul a Real.log R hc]
  refine (cfc_comp Real.exp (fun x => a * Real.log x) R
      (show IsSelfAdjoint R from h.1.isHermitian) (by fun_prop) (continuousOn_const.mul hc)).symm.trans ?_
  exact cfc_congr fun x hx => by simp only [Function.comp_apply,Real.rpow_def_of_pos (hs x hx),mul_comm]

theorem half_log_exp (h : IsFaithfulState R) :
    exp ((1/2 : ℝ) • cfc Real.log R) = CFC.sqrt R := by
  rw [power_formula h,CFC.sqrt_eq_rpow]

def targetPower (Y : Matrix ο ο ℂ) (x : ℝ) :=
  exp ((x/2) • cfc Real.log Y)

def sourcePower (R : Matrix ι ι ℂ) (x : ℝ) :=
  exp (((1-x)/2) • cfc Real.log R)

theorem targetPower_zero (Y : Matrix ο ο ℂ) : targetPower Y 0 = 1 := by
  simp [targetPower]

theorem sourcePower_zero (h : IsFaithfulState R) : sourcePower R 0 = CFC.sqrt R := by
  rw [sourcePower,sub_zero,half_log_exp h]

theorem targetPower_derivative (Y : Matrix ο ο ℂ) :
    HasDerivAt (targetPower Y) ((1/2:ℝ) • cfc Real.log Y) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).div_const 2
  simpa only [targetPower,zero_div,zero_smul,exp_zero,Matrix.mul_one,Function.comp_def]
    using! (hasDerivAt_exp_smul_const' (cfc Real.log Y) (0:ℝ)).scomp_of_eq 0 h (by norm_num)

theorem sourcePower_derivative (hR : IsFaithfulState R) :
    HasDerivAt (sourcePower R) ((-(1/2):ℝ) • (cfc Real.log R * CFC.sqrt R)) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_sub 1).div_const 2
  simpa only [sourcePower,neg_div,half_log_exp hR,Function.comp_def]
    using! (hasDerivAt_exp_smul_const' (cfc Real.log R) (1/2:ℝ)).scomp_of_eq 0 h
      (by norm_num)

theorem inverse_derivative {M : ℝ → Matrix ο ο ℂ} {A : Matrix ο ο ℂ}
    (h : M 0 = 1) (hm : HasDerivAt M A 0) :
    HasDerivAt (fun x => (M x)⁻¹) (-A) 0 := by
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ο ο ℂ)ˣ)).comp_hasDerivAt_of_eq
    (0:ℝ) hm (by simpa using h.symm)
  simpa only [Function.comp_def,nonsing_inv_eq_ringInverse,_root_.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one]
    using! b

def branchRight (K : Matrix ο ι ℂ) (X : Matrix ο ο ℂ) :
    Matrix ι ι ℂ →L[ℝ] Matrix ο ι ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun Y := X * K * Y
    map_add' _ _ := Matrix.mul_add _ _ _
    map_smul' := by intro r Y; rw [Matrix.mul_smul,RingHom.id_apply] }

def branchProduct (K : Matrix ο ι ℂ) :
    Matrix ο ο ℂ →L[ℝ] Matrix ι ι ℂ →L[ℝ] Matrix ο ι ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := branchRight K
    map_add' := by
      intro X Y
      apply ContinuousLinearMap.ext
      intro Z
      change (X+Y)*K*Z = X*K*Z + Y*K*Z
      rw [Matrix.add_mul,Matrix.add_mul]
    map_smul' := by
      intro r X
      apply ContinuousLinearMap.ext
      intro Z
      change (r • X)*K*Z = r • (X*K*Z)
      rw [Matrix.smul_mul,Matrix.smul_mul] }

def stripBranch (K : Matrix ο ι ℂ) (R : Matrix ι ι ℂ) (Y : Matrix ο ο ℂ)
    (M : ℝ → Matrix ο ο ℂ) (L : ℝ → Matrix ι ι ℂ) (x : ℝ) :=
  targetPower Y x * (M x)⁻¹ * K * (L x * sourcePower R x)

variable {M : ℝ → Matrix ο ο ℂ} {L : ℝ → Matrix ι ι ℂ}
    {P : Matrix ο ο ℂ} {Q : Matrix ι ι ℂ}

theorem stripBranch_zero (K : Matrix ο ι ℂ) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1) :
    stripBranch K R Y M L 0 = K * CFC.sqrt R := by
  rw [stripBranch,targetPower_zero,sourcePower_zero hR,hM,hL,inv_one,
    Matrix.one_mul,Matrix.one_mul,Matrix.one_mul]

omit [DecidableEq ι] [DecidableEq ο] in
theorem branchProduct_apply (K : Matrix ο ι ℂ) (U : Matrix ο ο ℂ)
    (V : Matrix ι ι ℂ) : branchProduct K U V = U * K * V := rfl

theorem product_derivative (K : Matrix ο ι ℂ) (dM : HasDerivAt M P 0)
    (dL : HasDerivAt L Q 0) :
    HasDerivAt (fun x => M x * K * L x) (P * K * L 0 + M 0 * K * Q) 0 := by
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear
    (B := branchProduct K) (u := M) (v := L) (u' := P) (v' := Q) (x := (0:ℝ))
    (fun _ => dM) (fun _ => dL)
  simp only [branchProduct_apply] at h
  rw [add_comm]
  exact h

theorem stripBranch_derivative (K : Matrix ο ι ℂ) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : HasDerivAt M ((1/2:ℝ) • P) 0) (dL : HasDerivAt L ((1/2:ℝ) • Q) 0) :
    HasDerivAt (stripBranch K R Y M L) ((1/2:ℝ) •
      ((cfc Real.log Y - P) * K * CFC.sqrt R +
      K * (Q - cfc Real.log R) * CFC.sqrt R)) 0 := by
  have left := (targetPower_derivative Y).mul (inverse_derivative hM dM)
  have right := dL.mul (sourcePower_derivative hR)
  have ld : HasDerivAt (fun x => targetPower Y x * (M x)⁻¹)
      ((1/2:ℝ) • (cfc Real.log Y - P)) 0 := by
    rw [smul_sub,sub_eq_add_neg]
    simpa only [hM,targetPower_zero,inv_one,Matrix.one_mul,Matrix.mul_one] using! left
  have rd : HasDerivAt (fun x => L x * sourcePower R x)
      ((1/2:ℝ) • ((Q - cfc Real.log R) * CFC.sqrt R)) 0 := by
    rw [Matrix.sub_mul,smul_sub,sub_eq_add_neg]
    simpa only [hL,sourcePower_zero hR,Matrix.one_mul,neg_smul,Matrix.smul_mul] using! right
  have h := product_derivative K ld rd
  rw [hM,hL,targetPower_zero,sourcePower_zero hR,inv_one,Matrix.one_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,
    ← Matrix.mul_assoc K] at h
  exact h

theorem branch_power_formula (K : Matrix ο ι ℂ) (hR : IsFaithfulState R)
    (hY : IsFaithfulState Y) (M : ℝ → Matrix ο ο ℂ) (L : ℝ → Matrix ι ι ℂ)
    (x : ℝ) :
    stripBranch K R Y M L x = Y ^ (x/2) * (M x)⁻¹ * K * L x * R ^ ((1-x)/2) := by
  rw [stripBranch,targetPower,sourcePower,power_formula hY,power_formula hR,
    ← Matrix.mul_assoc]

def branchVector (Φ : CPTPMap ι ο) (R : Matrix ι ι ℂ) (Y : Matrix ο ο ℂ)
    (M : ℝ → Matrix ο ο ℂ) (L : ℝ → Matrix ι ι ℂ) (x : ℝ) (j : Fin Φ.krausLen) :=
  stripBranch (Φ.kraus j) R Y M L x

def stripLoss (Φ : CPTPMap ι ο) (R : Matrix ι ι ℂ) (Y : Matrix ο ο ℂ)
    (M : ℝ → Matrix ο ο ℂ) (L : ℝ → Matrix ι ι ℂ) (x : ℝ) : ℝ :=
  1 - originPair Φ (CFC.sqrt R) (branchVector Φ R Y M L x)

def twiceAtZero (L : ℝ → Matrix ι ι ℂ) := (2:ℝ) • deriv L 0

def branchGradient (Φ : CPTPMap ι ο) (R : Matrix ι ι ℂ) (Y : Matrix ο ο ℂ)
    (M : ℝ → Matrix ο ο ℂ) (L : ℝ → Matrix ι ι ℂ) (j : Fin Φ.krausLen) :=
  (2:ℝ) • deriv (stripBranch (Φ.kraus j) R Y M L) 0

theorem factor_derivative (h : DifferentiableAt ℝ L 0) :
    HasDerivAt L ((1/2:ℝ) • twiceAtZero L) 0 := by
  rw [twiceAtZero,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
  exact h.hasDerivAt

theorem branch_step (Φ : CPTPMap ι ο) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : DifferentiableAt ℝ M 0) (dL : DifferentiableAt ℝ L 0) (j : Fin Φ.krausLen) :
    branchGradient Φ R Y M L j =
      (cfc Real.log Y - twiceAtZero M) * Φ.kraus j * CFC.sqrt R +
      Φ.kraus j * (twiceAtZero L - cfc Real.log R) * CFC.sqrt R := by
  rw [branchGradient,(stripBranch_derivative _ Y hR hM hL
    (factor_derivative dM) (factor_derivative dL)).deriv,
    smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

def originFunctional (Φ : CPTPMap ι ο) (Z : Matrix ι ι ℂ) :
    (Fin Φ.krausLen → Matrix ο ι ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := originPair Φ Z
    map_add' := by
      intro X Y
      simp [originPair,Matrix.add_mul,trace_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r X
      simp [originPair,Matrix.smul_mul,trace_smul,Finset.mul_sum] }

theorem loss_derivative (Φ : CPTPMap ι ο) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : DifferentiableAt ℝ M 0) (dL : DifferentiableAt ℝ L 0) :
    HasDerivAt (stripLoss Φ R Y M L)
      (-(1/2:ℝ) * originPair Φ (CFC.sqrt R) (branchGradient Φ R Y M L)) 0 := by
  have hv : HasDerivAt (branchVector Φ R Y M L)
      ((1/2:ℝ) • branchGradient Φ R Y M L) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    rw [Pi.smul_apply,branch_step Φ Y hR hM hL dM dL]
    exact stripBranch_derivative _ Y hR hM hL (factor_derivative dM) (factor_derivative dL)
  have h := ((originFunctional Φ (CFC.sqrt R)).hasFDerivAt.comp_hasDerivAt 0 hv).const_sub 1
  rw [map_smul,smul_eq_mul,← neg_mul] at h
  exact h

theorem loss_pair (Φ : CPTPMap ι ο) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : DifferentiableAt ℝ M 0) (dL : DifferentiableAt ℝ L 0) :
    2 * deriv (stripLoss Φ R Y M L) 0 =
      -originPair Φ (CFC.sqrt R) (branchGradient Φ R Y M L) := by
  rw [(loss_derivative Φ Y hR hM hL dM dL).deriv]
  ring

theorem root_product (hR : IsFaithfulState R) : CFC.sqrt R * (CFC.sqrt R)ᴴ = R := by
  have herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  rw [herm.eq]
  exact CFC.sqrt_mul_sqrt_self _ hR.1.isStrictlyPositive.nonneg

theorem origin_norm (Φ : CPTPMap ι ο) (hR : IsFaithfulState R) :
    originPair Φ (CFC.sqrt R) (fun j => Φ.kraus j * CFC.sqrt R) = 1 := by
  rw [origin_trace Φ _ R (root_product hR) 1 0 _ (by
    intro j
    rw [Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero])]
  simp only [evaluation,Matrix.mul_one,Matrix.mul_zero,Φ.apply_trace,hR.2,trace_zero,
    Complex.one_re,Complex.zero_re,add_zero]

theorem loss_zero (Φ : CPTPMap ι ο) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1) :
    stripLoss Φ R Y M L 0 = 0 := by
  have eq : branchVector Φ R Y M L 0 = fun j => Φ.kraus j * CFC.sqrt R :=
    funext fun j => stripBranch_zero _ _ hR hM hL
  rw [stripLoss,eq,origin_norm Φ hR,sub_self]

end

section
open scoped Matrix.Norms.Frobenius

def branchEnergy (Φ : CPTPMap ι ο) (G : Fin Φ.krausLen → Matrix ο ι ℂ) :=
  ∑ j, ‖G j‖^2

theorem loss_inward {M : ℝ → Matrix ο ο ℂ} {L : ℝ → Matrix ι ι ℂ}
    {x : ℝ} (hR : IsFaithfulState R)
    (h : branchEnergy Φ (branchVector Φ R Y M L x) ≤ 1) :
    0 ≤ stripLoss Φ R Y M L x := by
  let V (j : Fin Φ.krausLen) := Φ.kraus j * CFC.sqrt R
  let G := branchVector Φ R Y M L x
  have hh : 0 ≤ ∑ j, ‖G j - V j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [difference_square,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] at hh
  have hv := origin_norm Φ hR
  unfold originPair at hv
  unfold branchEnergy at h
  simp only [← square_trace] at h
  unfold stripLoss originPair
  unfold V G at hh
  linarith only [hh,h,hv]

end

section
open scoped Matrix.Norms.L2Operator

theorem loss_right (Φ : CPTPMap ι ο) (Y : Matrix ο ο ℂ)
    (hR : IsFaithfulState R) {M : ℝ → Matrix ο ο ℂ} {L : ℝ → Matrix ι ι ℂ}
    (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : DifferentiableAt ℝ M 0) (dL : DifferentiableAt ℝ L 0) :
    HasDerivWithinAt (stripLoss Φ R Y M L)
      (-(1/2:ℝ) * originPair Φ (CFC.sqrt R) (branchGradient Φ R Y M L)) (Set.Ioi 0) 0 :=
  (loss_derivative Φ Y hR hM hL dM dL).hasDerivWithinAt

theorem complex_factor {L : ℂ → Matrix ι ι ℂ} {Q : Matrix ι ι ℂ}
    (h : HasDerivAt L Q 0) : HasDerivAt (fun x : ℝ => L x) Q 0 := by
  have r := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  simpa only [Function.comp_def,Complex.ofReal_one,one_smul] using!
    h.scomp_of_eq (0:ℝ) r (by simp)

theorem trace_slope {M : ℝ → Matrix ο ο ℂ} {L : ℝ → Matrix ι ι ℂ}
    (hR : IsFaithfulState R) (hM : M 0 = 1) (hL : L 0 = 1)
    (dM : DifferentiableAt ℝ M 0) (dL : DifferentiableAt ℝ L 0)
    (contract : ∀ᶠ x in 𝓝[>] (0:ℝ), branchEnergy Φ (branchVector Φ R Y M L x) ≤ 1) :
    originPair Φ (CFC.sqrt R) (branchGradient Φ R Y M L) =
      evaluation (Φ.apply R) (cfc Real.log Y - twiceAtZero M) +
      evaluation R (twiceAtZero L - cfc Real.log R) ∧
    evaluation (Φ.apply R) (cfc Real.log Y - twiceAtZero M) +
      evaluation R (twiceAtZero L - cfc Real.log R) ≤ 0 := by
  have h := origin_trace Φ _ _ (root_product hR) _ _ _ (branch_step Φ Y hR hM hL dM dL)
  have i := inward_nonnegative ⟨_,loss_derivative Φ Y hR hM hL dM dL,
    loss_zero Φ Y hR hM hL,contract.mono fun _ hx => loss_inward hR hx⟩
  refine ⟨h,?_⟩
  rw [← h]
  linarith only [i]

structure ExpansionInput (J : SampleRegion n m e B x₀ δ A D q) (F : Motion Φ e)
    (T : Matrix ο ο ℂ) (Δ : ℝ) where
  μ : Measure (Coordinates (2*e))
  prob : IsProbabilityMeasure μ
  b : ℝ
  mass : 0 < b
  sampling : J.μ ≤ ENNReal.ofReal b⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix ι ι ℂ
  factor : ∀ᵐ y ∂μ, ∀ t, W (t,y) * (W (t,y))ᴴ = F.R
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

theorem ExpansionInput.integrable (P : ExpansionInput J F T Δ) :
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

def ExpansionInput.toOrigin (P : ExpansionInput J F T Δ) : OriginData J F T Δ where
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
