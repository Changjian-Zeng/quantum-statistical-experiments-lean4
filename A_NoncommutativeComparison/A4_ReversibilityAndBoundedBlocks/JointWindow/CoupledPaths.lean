import RealProducts
import ReturnWindow

set_option maxHeartbeats 1000000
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

structure CoupledPath (J : SampleRegion n m e B x₀ δ A D q)
    (F : Motion Φ e) (ρ : Space d) (ω : Space b) (a : ℝ) where
  μ : Measure (Coordinates (2*e))
  prob : IsProbabilityMeasure μ
  p : ℝ
  mass : 0 < p
  sampling : J.μ ≤ ENNReal.ofReal p⁻¹ • μ
  time : 2*J.τ ≤ 1
  uniform : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ))
  W : Sample e → Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ
  factor : ∀ᵐ y ∂μ, ∀ t, W (t,y) * (W (t,y))ᴴ = F.R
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

def CoupledPath.toExpansion (P : CoupledPath J F ρ ω a)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxMarginal (Φ.apply (jointState n ρ ω)) = ω) (le : m ≤ n) :
    ExpansionInput J F (jointState m ρ ω) (((n-m:ℕ):ℝ)*a) := by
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

theorem coupled_rank (P : CoupledPath J F ρ ω a)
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
  refine tested_assisted scale hρ hω unit orbit fix factor h ?_ hr
  rw [mul_comm]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _) (abs_nonneg _)

end LieMemory
