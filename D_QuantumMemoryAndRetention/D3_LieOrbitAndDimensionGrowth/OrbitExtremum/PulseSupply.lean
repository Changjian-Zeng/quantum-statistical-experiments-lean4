import PulseTrace

set_option maxHeartbeats 1600000

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology Kronecker

variable {d n m e k r b : ℕ} {A D q δ a c : ℝ}
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {J : SampleRegion n m e B x₀ δ A D q} {N : ReadoutData d k}
  {ρ : Space d} {ω : Space b}
  {Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b)} {F : Motion Φ e}

section
open scoped Matrix.Norms.L2Operator

structure TraceCoupledPath (J : SampleRegion n m e B x₀ δ A D q)
    (F : Motion Φ e) (ρ : Space d) (ω : Space b) (a : ℝ) where
  μ : Measure (Coordinates (2*e))
  prob : IsProbabilityMeasure μ
  p : ℝ
  mass : 0 < p
  sampling : J.μ ≤ ENNReal.ofReal p⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ
  factor : ∀ᵐ y ∂μ, ∀ t, (W (t,y) * (W (t,y))ᴴ).trace = 1
  cont : ∀ᵐ y ∂μ, Continuous (fun t => F.boundary W (t,y))
  source : F.R = jointState n ρ ω
  S : Coordinates (2*e) → ℂ → Space d
  U : Coordinates (2*e) → ℂ → Space b
  system : normalizedField S
  auxiliary : normalizedField U
  finite : Integrable (doubledField S) μ
  mean : cfc Real.log ρ = (∫ y, doubledField S y ∂μ) + a • (1 : Space d)
  contract : ∀ Y, IsFaithfulState Y → ∀ᵐ y ∂μ, ∀ᶠ x in 𝓝[>] (0:ℝ),
    branchEnergy Φ (branchVector Φ F.R Y (realProduct m S U y) (realProduct n S U y) x) ≤ 1
  compare : ∀ᵐ y ∂μ, LeftComparison (fun t => F.boundary W (t,y))
    (stripLoss Φ F.R (jointState m ρ ω) (realProduct m S U y) (realProduct n S U y))
  delay : 16 * kernelSize * J.τ * (((n-m:ℕ):ℝ)*a) ≤ p

def TraceCoupledPath.toExpansion (P : TraceCoupledPath J F ρ ω a)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxMarginal (Φ.apply (jointState n ρ ω)) = ω) (le : m ≤ n) :
    TraceExpansionInput J F (jointState m ρ ω) (((n-m:ℕ):ℝ)*a) := by
  let _ := P.prob
  have h := real_average (Φ := Φ) P.system P.auxiliary hρ hω fixed P.finite P.mean le
  refine {
    μ := P.μ, prob := P.prob, b := P.p, mass := P.mass, sampling := P.sampling
    time := P.time, uniform := P.uniform, W := P.W, factor := P.factor, cont := P.cont
    faithful := ?_, M := realProduct m P.S P.U, L := realProduct n P.S P.U
    regular := ?_, contract := P.contract, compare := P.compare, delay := P.delay
    finite := ?_, total := ?_ }
  · rw [P.source]
    exact tensor_reference hρ hω
  · refine Eventually.of_forall fun y => ?_
    have i := real_product_at m P.system P.auxiliary y
    have j := real_product_at n P.system P.auxiliary y
    exact ⟨i.1,j.1,i.2.differentiableAt,j.2.differentiableAt⟩
  · rw [P.source]
    exact h.1
  · rw [P.source]
    exact h.2

end

open scoped Matrix.Norms.Frobenius

theorem mass_coupled_rank (P : TraceCoupledPath J F ρ ω a)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (le : m ≤ n) (scale : ResolutionScale J N |a| c)
    {H : Sample e → Space d} {V : Sample e → Space b}
    {Y : Sample e → Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ}
    (unit : ∀ᵐ z ∂J.ν.prod J.μ, (V z)ᴴ * V z = 1)
    (orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂J.ν.prod J.μ, Y z * jointState m ρ ω * (Y z)ᴴ = jointState m ρ ω)
    (factor : ∀ᵐ z ∂J.ν.prod J.μ, F.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z)
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  have h := (P.toExpansion hρ hω fixed le).toOrigin
  refine mass_tested_assisted scale hρ hω unit orbit fix factor h ?_ hr
  rw [mul_comm]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _) (abs_nonneg _)

end LieMemory
end

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Topology Kronecker Matrix.Norms.Frobenius

variable {d n m e b h k : ℕ} {R : ℝ} {ρ : Space d} {ω : Space b}
  {Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b)} {X : Fin h → Space d}

structure TraceOrbitWitness (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (ρ : Space d) (ω : Space b) (e : ℕ) (R : ℝ) where
  B : ℝ → Coordinates (2*e) → Space d
  x₀ : Coordinates (2*e)
  δ : ℝ
  A : ℝ
  D : ℝ
  q : ℝ
  a : ℝ
  c : ℝ
  u : ℕ
  N : ReadoutData d u
  J : SampleRegion n m e B x₀ δ A D q
  F : Motion Φ e
  scale : ResolutionScale J N |a| c
  P : TraceCoupledPath J F ρ ω a
  H : Sample e → Space d
  V : Sample e → Space b
  Y : Sample e → Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ
  unit : ∀ᵐ z ∂J.ν.prod J.μ, (V z)ᴴ * V z = 1
  orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2
  fix : ∀ᵐ z ∂J.ν.prod J.μ, Y z * jointState m ρ ω * (Y z)ᴴ = jointState m ρ ω
  factor : ∀ᵐ z ∂J.ν.prod J.μ, F.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z
  bound : D * (4*A/(c*q))^(2*e) ≤ R

theorem TraceOrbitWitness.rank (P : TraceOrbitWitness Φ ρ ω e R)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (le : m ≤ n) (hr : ∀ j, (Φ.kraus j).rank ≤ k) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  refine (mass_coupled_rank P.P hρ hω fixed le P.scale P.unit P.orbit P.fix P.factor hr).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.bound (by norm_num))
      (by positivity)) (Nat.cast_nonneg _)

def TraceWitnessSupply (X : Fin h → Space d) (ρ : Space d) (e : ℕ) (R : ℝ) (n m : ℕ) :=
  ∀ b, 0 < b → ∀ A : Fin h → Space b, (∀ i, (A i).PosDef) →
    ∀ ω : Space b, IsFaithfulState ω →
    ∀ Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b),
    auxMarginal (Φ.apply (jointState n ρ ω)) = ω →
    (∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i) →
    Nonempty (TraceOrbitWitness Φ ρ ω e R)

theorem mass_supplied_rank (hs : TraceWitnessSupply X ρ e R n m) (hρ : IsFaithfulState ρ)
    (le : m ≤ n) (s : stationaryComparison k (copies X n) (copies X m) (tensorPowerMat ρ n)) :
    (m:ℝ)^e ≤ 4 * R * (((n-m:ℕ):ℝ)+1)^(3*e) * k := by
  obtain ⟨b,hb,A,hA,ω,hω,Φ,hr,hf,hc⟩ := s
  exact (hs b hb A hA ω hω Φ hf hc).some.rank hρ hω hf le hr

end LieMemory
end

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {h d n m k : ℕ} {X : Fin h → Space d} {aux : Bool} {R : ℝ}

theorem mass_faithful_uniform (aux : Bool) (hx : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    {ρ : Space d} (hρ : IsFaithfulState ρ) (hr : 0 < R)
    (tests : 0 < exponent X a → ∀ n m : ℕ, 0 < m → m ≤ n →
      1 < (m:ℝ) / (((n-m:ℕ):ℝ)+1)^3 → TraceWitnessSupply X ρ (exponent X a) R n m) :
    Uniform X aux (exponent X a) := by
  obtain ⟨t,ht,upper⟩ := memory_upper hx a
  let e := exponent X a
  let c := min 1 (4*R)⁻¹
  refine ⟨c, (t:ℝ)^e, by unfold c; positivity, by positivity, fun n m le => ⟨?_, ?_⟩⟩
  · have hf := optimal aux hx le
    have k : 1 ≤ (cost aux X n m : ℝ) := by exact_mod_cast hf.1
    have c1 : c ≤ 1 := min_le_left _ _
    by_cases he : exponent X a = 0
    · rw [he,pow_zero,mul_one]
      exact c1.trans k
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero,zero_div,max_eq_left zero_le_one,one_pow,mul_one]
      exact c1.trans k
    let b : ℝ := ((n-m:ℕ):ℝ)+1
    by_cases hsmall : (m:ℝ) / b^3 ≤ 1
    · rw [max_eq_left hsmall,one_pow,mul_one]
      exact c1.trans k
    rw [max_eq_right (le_of_not_ge hsmall)]
    have h := mass_supplied_rank (tests (Nat.pos_of_ne_zero he) n m (Nat.pos_of_ne_zero hm) le
      (lt_of_not_ge hsmall)) hρ le (feasible_stationary hx hf (tensorPowerMat_isFaithfulState hρ n))
    have bp : 0 < b := by unfold b; positivity
    change c * ((m:ℝ) / b^3)^e ≤ _
    refine (mul_le_mul_of_nonneg_right (min_le_right 1 (4*R)⁻¹) (by positivity)).trans ?_
    rw [div_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact h.trans_eq (by change 4 * R * b^(3*e) * _ = _; ring)
  · exact_mod_cast upper aux n m le

end LieMemory
end

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon Filter
open scoped MatrixOrder ComplexOrder Topology Kronecker
variable {d n m e b u h : ℕ} {ρ : Space d} {ω : Space b} {X : Fin h → Space d}
  {Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b)}
  {S : Coordinates (2*e) → ℂ → Space d} {μ : Measure (Coordinates (2*e))}

section
open scoped Matrix.Norms.L2Operator

structure TraceStripMotion (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (ρ : Space d) (ω : Space b) (e : ℕ)
    (S : Coordinates (2*e) → ℂ → Space d) (μ : Measure (Coordinates (2*e))) where
  F : Motion Φ e
  W : Sample e → Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ
  source : F.R = jointState n ρ ω
  factor : ∀ᵐ y ∂μ, ∀ t, (W (t,y) * (W (t,y))ᴴ).trace = 1
  cont : ∀ᵐ y ∂μ, Continuous (fun t => F.boundary W (t,y))
  U : Coordinates (2*e) → ℂ → Space b
  auxiliary : normalizedField U
  contract : ∀ T, IsFaithfulState T → ∀ᵐ y ∂μ, ∀ᶠ x in 𝓝[>] (0:ℝ),
    branchEnergy Φ (branchVector Φ F.R T (realProduct m S U y) (realProduct n S U y) x) ≤ 1
  compare : ∀ᵐ y ∂μ, LeftComparison (fun t => F.boundary W (t,y))
    (stripLoss Φ F.R (jointState m ρ ω) (realProduct m S U y) (realProduct n S U y))
  V : Sample e → Space b
  Y : Sample e → Matrix (Word d m × Fin b) (Word d m × Fin b) ℂ
  unit : ∀ z, (V z)ᴴ * V z = 1
  fix : ∀ z, Y z * jointState m ρ ω * (Y z)ᴴ = jointState m ρ ω
  product : ∀ z, F.U z = (tensorPowerMat (boundaryMotion S z.1 z.2) m ⊗ₖ V z) * Y z

def TraceStripSupply (X : Fin h → Space d) (ρ : Space d) (e : ℕ)
    (S : Coordinates (2*e) → ℂ → Space d) (μ : Measure (Coordinates (2*e))) (n m : ℕ) :=
  ∀ b, 0 < b → ∀ A : Fin h → Space b, (∀ i, (A i).PosDef) →
    ∀ ω : Space b, IsFaithfulState ω →
    ∀ Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b),
    auxMarginal (Φ.apply (jointState n ρ ω)) = ω →
    (∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i) →
    Nonempty (TraceStripMotion Φ ρ ω e S μ)

end

open scoped Matrix.Norms.L2Operator

theorem mass_sample_witness {δ A D q c a : ℝ} {N : ReadoutData d u}
    {J : SampleRegion n m e (rotated (boundaryMotion S) ρ) 0 δ A D q}
    (hs : normalizedField S) (hi : Integrable (doubledField S) μ)
    (hm : cfc Real.log ρ = (∫ y, doubledField S y ∂μ) + a • (1 : Space d))
    (sc : ResolutionScale J N |a| c) (param : J.μ = μ) (ht : 2*J.τ ≤ 1)
    (time : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ)))
    (hd : 16 * kernelSize * J.τ * (((n-m:ℕ):ℝ)*a) ≤ 1)
    (supply : TraceStripSupply X ρ e S μ n m) :
    TraceWitnessSupply X ρ e (D * (4*A/(c*q))^(2*e)) n m := by
  intro b hb T hT ω hω Φ fixed le
  obtain ⟨P⟩ := supply b hb T hT ω hω Φ fixed le
  have hp : IsProbabilityMeasure μ := param ▸ J.parameterLaw
  let C : TraceCoupledPath J P.F ρ ω a :=
    ⟨μ,hp,1,zero_lt_one,by simp [param],ht,time,P.W,P.factor,P.cont,P.source,
      S,P.U,hs,P.auxiliary,hi,hm,P.contract,P.compare,hd⟩
  exact ⟨⟨_,0,δ,A,D,q,a,c,u,N,J,P.F,sc,C,(boundaryMotion S).uncurry,
    P.V,P.Y,Eventually.of_forall P.unit,Eventually.of_forall (fun _ => rfl),
    Eventually.of_forall P.fix,Eventually.of_forall P.product,le_rfl⟩⟩

end LieMemory
end
