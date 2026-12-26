import OrbitAssembly

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory NormedSpace MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
  {d e n m : ℕ}

def auxiliaryMarginal (A : Matrix (ι × α) (ι × α) ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y => ∑ i, A (i,x) (i,y)

omit [DecidableEq α] in
theorem marginal_evaluation (A : Matrix (ι × α) (ι × α) ℂ) (K : Matrix α α ℂ) :
    evaluation A ((1 : Matrix ι ι ℂ) ⊗ₖ K) = evaluation (auxiliaryMarginal A) K := by
  unfold evaluation
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Matrix.mul_apply,
    auxiliaryMarginal,Matrix.of_apply,kronecker_apply,Matrix.one_apply,ite_mul,zero_mul,
    one_mul,mul_ite,mul_zero,← Finset.ite_sum_zero,Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _),Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq ι] [DecidableEq α] [Fintype α] in
theorem marginal_tensor (A : Matrix ι ι ℂ) (K : Matrix α α ℂ) (h : A.trace = 1) :
    auxiliaryMarginal (A ⊗ₖ K) = K := by
  ext x y
  simp only [auxiliaryMarginal,Matrix.of_apply,kronecker_apply,← Finset.sum_mul]
  change A.trace * K x y = _
  rw [h,one_mul]

def firstEmbedding (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] :
    Matrix ι ι ℂ →+* Matrix (ι × α) (ι × α) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix α α ℂ)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_mul' := by intro X Y; rw [← mul_kronecker_mul,Matrix.one_mul]
  map_add' := by intro X Y; rw [add_kronecker]

def lastEmbedding (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] :
    Matrix α α ℂ →+* Matrix (ι × α) (ι × α) ℂ where
  toFun Y := (1 : Matrix ι ι ℂ) ⊗ₖ Y
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_mul' := by intro X Y; rw [← mul_kronecker_mul,Matrix.one_mul]
  map_add' := by intro X Y; rw [kronecker_add]

def factorSum (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) :=
  X ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Y

theorem exponential_factorSum (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) :
    exp (factorSum X Y) = exp X ⊗ₖ exp Y := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := .restrictScalars ℚ ℂ _
  have e : Continuous (firstEmbedding ι α) :=
    ((kroneckerBilinear (R := ℂ)).flip (1 : Matrix α α ℂ) :
      Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × α) (ι × α) ℂ).continuous_of_finiteDimensional
  have f : Continuous (lastEmbedding ι α) :=
    (kroneckerBilinear (R := ℂ) (1 : Matrix ι ι ℂ) :
      Matrix α α ℂ →ₗ[ℂ] Matrix (ι × α) (ι × α) ℂ).continuous_of_finiteDimensional
  have h : Commute (X ⊗ₖ (1 : Matrix α α ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ Y) := by
    unfold Commute SemiconjBy
    simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have left : exp (X ⊗ₖ (1 : Matrix α α ℂ)) = exp X ⊗ₖ (1 : Matrix α α ℂ) :=
    (NormedSpace.map_exp _ e X).symm
  have right : exp ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = (1 : Matrix ι ι ℂ) ⊗ₖ exp Y :=
    (NormedSpace.map_exp _ f Y).symm
  rw [factorSum,Matrix.exp_add_of_commute _ _ h,left,right,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

def jointGenerator (n : ℕ) (X : Space d) (K : Matrix α α ℂ) := factorSum (tensorMatrix n X) K

def jointState (n : ℕ) (ρ : Space d) (ω : Matrix α α ℂ) := tensorPowerMat ρ n ⊗ₖ ω

theorem joint_log (n : ℕ) {ρ : Space d} {ω : Matrix α α ℂ}
    (hρ : ρ.PosDef) (hω : ω.PosDef) :
    cfc Real.log (jointState n ρ ω) = jointGenerator n (cfc Real.log ρ) (cfc Real.log ω) := by
  have h1 : (CFC.log ρ).IsHermitian := cfc_predicate Real.log _
  have h2 : (CFC.log ω).IsHermitian := cfc_predicate Real.log _
  have h3 : (tensorMatrix n (CFC.log ρ))ᴴ = tensorMatrix n (CFC.log ρ) := by
    simp only [tensor_expand,conjTranspose_sum,← tensor_site_star,h1.eq]
  have h : IsSelfAdjoint (jointGenerator n (CFC.log ρ) (CFC.log ω)) := by
    change (jointGenerator n (CFC.log ρ) (CFC.log ω))ᴴ = _
    rw [jointGenerator,factorSum,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_kronecker,h3,h2.eq,conjTranspose_one,conjTranspose_one]
  have he : exp (jointGenerator n (CFC.log ρ) (CFC.log ω)) = jointState n ρ ω := by
    rw [jointGenerator,exponential_factorSum,tensor_exp,CFC.exp_log _ hρ.isStrictlyPositive,
      CFC.exp_log _ hω.isStrictlyPositive]
    rfl
  rw [← he]
  exact CFC.log_exp _ h

omit [DecidableEq α] [Fintype α] in
theorem tensor_trace_one {ρ : Space d} (hρ : ρ.trace = 1) (n : ℕ) :
    (tensorPowerMat ρ n).trace = 1 := by
  rw [tensorPowerMat_trace,hρ,one_pow]

omit [DecidableEq α] in
theorem joint_trace {ρ : Space d} {ω : Matrix α α ℂ} (hρ : ρ.trace = 1)
    (hω : ω.trace = 1) (n : ℕ) : (jointState n ρ ω).trace = 1 := by
  rw [jointState,trace_kronecker,tensor_trace_one hρ,hω,mul_one]

def systemTrace (A : Matrix (TensorWord d n × α) (TensorWord d n × α) ℂ) : Space d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => evaluation A (tensorMatrix n X ⊗ₖ (1 : Matrix α α ℂ))
    map_add' := by
      intro X Y
      rw [map_add,add_kronecker]
      simp only [evaluation,Matrix.mul_add,trace_add,Complex.add_re]
    map_smul' := by
      intro r X
      have hh : tensorMatrix n (r • X) = r • tensorMatrix n X :=
        ((tensorMatrix n).restrictScalars ℝ).map_smul r X
      rw [hh,smul_kronecker]
      simp only [evaluation,Matrix.mul_smul,trace_smul,Complex.real_smul,
        Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul] }

theorem system_scalar {A : Matrix (TensorWord d n × α) (TensorWord d n × α) ℂ}
    (ha : A.trace = 1) (r : ℝ) :
    systemTrace A (r • (1 : Space d)) = (n:ℝ)*r := by
  rw [map_smul]
  change r * evaluation A (tensorMatrix n (1 : Space d) ⊗ₖ (1 : Matrix α α ℂ)) = _
  have h1 : tensorMatrix n (1 : Space d) = (n:ℂ) • (1 : TensorMat d n) := by
    simp only [tensor_expand,site_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  rw [h1,smul_kronecker,one_kronecker_one,evaluation,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    ha,smul_eq_mul,mul_one,Complex.natCast_re,mul_comm]

theorem split_evaluation (A : Matrix (TensorWord d n × α) (TensorWord d n × α) ℂ)
    (X : Space d) (K : Matrix α α ℂ) :
    evaluation A (jointGenerator n X K) = systemTrace A X + evaluation (auxiliaryMarginal A) K := by
  rw [jointGenerator,factorSum,← marginal_evaluation]
  change _ = evaluation A _ + _
  simp only [evaluation,Matrix.mul_add,trace_add,Complex.add_re]

omit [DecidableEq ι] in
theorem subtract_evaluation (A X Y : Matrix ι ι ℂ) :
    evaluation A (X-Y) = evaluation A X - evaluation A Y := by
  rw [evaluation,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rfl

variable {ρ : Space d} {σ : Space e} {ω : Matrix α α ℂ}
  {Φ : CPTPMap (TensorWord d n × α) (TensorWord e m × α)}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def alongGenerator (n : ℕ) (X : Ω → Space d) (K : Ω → Matrix α α ℂ) :=
  fun y => jointGenerator n (X y) (K y)

omit [MeasurableSpace Ω] in
theorem cancel_auxiliary (hρ : IsFaithfulState ρ) (hσ : IsFaithfulState σ)
    (hω : IsFaithfulState ω) (fixed : auxiliaryMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (M : Ω → Space e) (L : Ω → Space d) (K : Ω → Matrix α α ℂ) (y : Ω) :
    traceDeficit Φ (jointState n ρ ω) (jointState m σ ω)
      (alongGenerator m M K) (alongGenerator n L K) y =
      systemTrace (Φ.apply (jointState n ρ ω)) (M y - cfc Real.log σ) +
      systemTrace (jointState n ρ ω) (cfc Real.log ρ - L y) := by
  have h : auxiliaryMarginal (jointState n ρ ω) = ω :=
    marginal_tensor _ _ (tensor_trace_one hρ.2 n)
  simp only [traceDeficit,alongGenerator,joint_log n hρ.1 hω.1,joint_log m hσ.1 hω.1,
    subtract_evaluation,split_evaluation,fixed,h,map_sub]
  ring

def pathDifference (Φ : CPTPMap (TensorWord d n × α) (TensorWord e m × α))
    (ρ : Space d) (σ : Space e) (ω : Matrix α α ℂ)
    (M : Ω → Space e) (L : Ω → Space d) (K : Ω → Matrix α α ℂ) :=
  traceDeficit Φ (jointState n ρ ω) (jointState m σ ω)
    (alongGenerator m M K) (alongGenerator n L K)

theorem cancel_average {M : Ω → Space e} {L : Ω → Space d} (K : Ω → Matrix α α ℂ)
    (hρ : IsFaithfulState ρ) (hσ : IsFaithfulState σ) (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (hm : Integrable M μ) (hl : Integrable L μ)
    {a b : ℝ} (ha : cfc Real.log ρ = (∫ y, L y ∂μ) + a • (1 : Space d))
    (hb : cfc Real.log σ = (∫ y, M y ∂μ) + b • (1 : Space e)) :
    Integrable (pathDifference Φ ρ σ ω M L K) μ ∧
      (∫ y, pathDifference Φ ρ σ ω M L K y ∂μ) = (n:ℝ)*a - (m:ℝ)*b := by
  let R := jointState n ρ ω
  let P := systemTrace (Φ.apply R)
  let Q := systemTrace R
  let u := fun y => M y - cfc Real.log σ
  let v := fun y => cfc Real.log ρ - L y
  have eu : Integrable u μ := hm.sub (integrable_const _)
  have ev : Integrable v μ := (integrable_const _).sub hl
  have ep : Integrable (fun y => P (u y)) μ := P.integrable_comp eu
  have eq : Integrable (fun y => Q (v y)) μ := Q.integrable_comp ev
  have he : pathDifference Φ ρ σ ω M L K =
      fun y => P (u y) + Q (v y) := funext (cancel_auxiliary hρ hσ hω fixed M L K)
  have hu : (∫ y, u y ∂μ) = -(b • (1 : Space e)) := by
    unfold u
    rw [integral_sub hm (integrable_const _),integral_const,probReal_univ,one_smul,hb]
    abel
  have hv : (∫ y, v y ∂μ) = a • (1 : Space d) := by
    unfold v
    rw [integral_sub (integrable_const _) hl,integral_const,probReal_univ,one_smul,ha]
    abel
  have t : R.trace = 1 := joint_trace hρ.2 hω.2 n
  have s : (Φ.apply R).trace = 1 := (Φ.apply_trace R).trans t
  rw [he]
  refine ⟨ep.add eq,?_⟩
  rw [integral_add ep eq,P.integral_comp_comm eu,Q.integral_comp_comm ev,hu,hv,map_neg]
  unfold P Q
  rw [system_scalar s,system_scalar t]
  ring

theorem common_average {M L : Ω → Space d} (K : Ω → Matrix α α ℂ)
    {Ψ : CPTPMap (TensorWord d n × α) (TensorWord d m × α)}
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Ψ.apply (jointState n ρ ω)) = ω)
    (hm : Integrable M μ) (hl : Integrable L μ)
    {a : ℝ} (ha : cfc Real.log ρ = (∫ y, L y ∂μ) + a • (1 : Space d))
    (he : (∫ y, M y ∂μ) = ∫ y, L y ∂μ) (h : m ≤ n) :
    Integrable (pathDifference Ψ ρ ρ ω M L K) μ ∧
      (∫ y, pathDifference Ψ ρ ρ ω M L K y ∂μ) = ((n-m:ℕ):ℝ)*a ∧
      (∫ y, pathDifference Ψ ρ ρ ω M L K y ∂μ) ≤ |a| * (((n-m:ℕ):ℝ)+1) := by
  have hb : cfc Real.log ρ = (∫ y, M y ∂μ) + a • (1 : Space d) := by rw [he,ha]
  obtain ⟨hi,ht⟩ := cancel_average K hρ hρ hω fixed hm hl ha hb
  rw [← sub_mul,← Nat.cast_sub h] at ht
  refine ⟨hi,ht,?_⟩
  rw [ht,mul_comm]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _) (abs_nonneg _)

def logOffset (X : Space d) := -Real.log (exp X).trace.re

theorem gibbs_log [NeZero d] {X : Space d} (hX : X.IsHermitian) :
    cfc Real.log (gibbs X) = X + logOffset X • (1 : Space d) := by
  have hp := Complex.pos_iff.mp (exp_positive hX).trace_pos
  have he : ((exp X).trace.re : ℂ) = (exp X).trace := by
    apply Complex.ext
    · rfl
    exact hp.2
  have hs (r : ℝ) : exp (r • (1 : Space d)) = Real.exp r • (1 : Space d) := by
    rw [Real.exp_eq_exp_ℝ,← Algebra.algebraMap_eq_smul_one,← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one]
  have hh : IsSelfAdjoint (X + logOffset X • (1 : Space d)) :=
    IsSelfAdjoint.add (show IsSelfAdjoint X from hX)
      (by rw [IsSelfAdjoint,star_smul,star_one,star_trivial])
  have hg : exp (X + logOffset X • (1 : Space d)) = gibbs X := by
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right X).smul_right _),hs,
      Matrix.mul_smul,Matrix.mul_one,logOffset,Real.exp_neg,Real.exp_log hp.1,gibbs,
      ← Complex.coe_smul,Complex.ofReal_inv,he]
  rw [← hg]
  exact CFC.log_exp _ hh

theorem cancel_gibbs [NeZero d] [NeZero e] {M : Ω → Space e} {L : Ω → Space d}
    (K : Ω → Matrix α α ℂ) (hω : IsFaithfulState ω)
    (hm : Integrable M μ) (hl : Integrable L μ)
    (hM : (∫ y, M y ∂μ).IsHermitian) (hL : (∫ y, L y ∂μ).IsHermitian)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n (gibbs (∫ y, L y ∂μ)) ω)) = ω) :
    let X := ∫ y, L y ∂μ
    let Y := ∫ y, M y ∂μ
    let D := pathDifference Φ (gibbs X) (gibbs Y) ω M L K
    Integrable D μ ∧ (∫ y, D y ∂μ) = (n:ℝ)*logOffset X - (m:ℝ)*logOffset Y :=
  cancel_average K (gibbs_faithful hL) (gibbs_faithful hM) hω fixed hm hl
    (gibbs_log hL) (gibbs_log hM)

theorem cancelled_origin {M : Ω → Space e} {L : Ω → Space d} (K : Ω → Matrix α α ℂ)
    (hρ : IsFaithfulState ρ) (hσ : IsFaithfulState σ) (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (hm : Integrable M μ) (hl : Integrable L μ)
    {a b : ℝ} (ha : cfc Real.log ρ = (∫ y, L y ∂μ) + a • (1 : Space d))
    (hb : cfc Real.log σ = (∫ y, M y ∂μ) + b • (1 : Space e))
    (Z : Matrix (TensorWord d n × α) (TensorWord d n × α) ℂ)
    (hz : Z * Zᴴ = jointState n ρ ω)
    (T : Matrix (TensorWord e m × α) (TensorWord e m × α) ℂ)
    (G : Ω → Fin Φ.krausLen → Matrix (TensorWord e m × α) (TensorWord d n × α) ℂ)
    (V : Ω → ℝ)
    (step : ∀ᵐ y ∂μ, ∀ j, G y j =
      (cfc Real.log T - jointGenerator m (M y) (K y)) * Φ.kraus j * Z +
      Φ.kraus j * (jointGenerator n (L y) (K y) - cfc Real.log (jointState n ρ ω)) * Z)
    (pair : ∀ᵐ y ∂μ, 2 * V y = -originPair Φ Z (G y)) :
    2 * (∫ y, V y ∂μ) = (n:ℝ)*a - (m:ℝ)*b -
      evaluation (Φ.apply (jointState n ρ ω)) (cfc Real.log T - cfc Real.log (jointState m σ ω)) := by
  obtain ⟨hi,ht⟩ := cancel_average K hρ hσ hω fixed hm hl ha hb
  rw [← ht]
  exact averaged_trace Φ Z _ hz T _ _ _ G V step pair hi

end LieMemory
