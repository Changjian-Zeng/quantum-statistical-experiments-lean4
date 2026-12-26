import UniformPaths
import RotationGeometry

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory QuantumCommon Filter
open scoped MatrixOrder ComplexOrder Topology Kronecker
variable {d n m e b u h : ℕ} {ρ : Space d} {ω : Space b} {X : Fin h → Space d}
  {Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b)}
  {S : Coordinates (2*e) → ℂ → Space d} {μ : Measure (Coordinates (2*e))}

section
open scoped Matrix.Norms.L2Operator

structure StripMotion (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (ρ : Space d) (ω : Space b) (e : ℕ)
    (S : Coordinates (2*e) → ℂ → Space d) (μ : Measure (Coordinates (2*e))) where
  F : Motion Φ e
  W : Sample e → Matrix (Word d n × Fin b) (Word d n × Fin b) ℂ
  source : F.R = jointState n ρ ω
  factor : ∀ᵐ y ∂μ, ∀ t, W (t,y) * (W (t,y))ᴴ = F.R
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

def StripSupply (X : Fin h → Space d) (ρ : Space d) (e : ℕ)
    (S : Coordinates (2*e) → ℂ → Space d) (μ : Measure (Coordinates (2*e))) (n m : ℕ) :=
  ∀ b, 0 < b → ∀ A : Fin h → Space b, (∀ i, (A i).PosDef) →
    ∀ ω : Space b, IsFaithfulState ω →
    ∀ Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b),
    auxMarginal (Φ.apply (jointState n ρ ω)) = ω →
    (∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i) →
    Nonempty (StripMotion Φ ρ ω e S μ)

end

open scoped Matrix.Norms.L2Operator

theorem sample_witness {δ A D q c a : ℝ} {N : ReadoutData d u}
    {J : SampleRegion n m e (rotated (boundaryMotion S) ρ) 0 δ A D q}
    (hs : normalizedField S) (hi : Integrable (doubledField S) μ)
    (hm : cfc Real.log ρ = (∫ y, doubledField S y ∂μ) + a • (1 : Space d))
    (sc : ResolutionScale J N |a| c) (param : J.μ = μ) (ht : 2*J.τ ≤ 1)
    (time : J.ν = ENNReal.ofReal J.τ⁻¹ • volume.restrict (Set.Icc J.τ (2*J.τ)))
    (hd : 16 * kernelSize * J.τ * (((n-m:ℕ):ℝ)*a) ≤ 1)
    (supply : StripSupply X ρ e S μ n m) :
    WitnessSupply X ρ e (D * (4*A/(c*q))^(2*e)) n m := by
  intro b hb T hT ω hω Φ fixed le
  obtain ⟨P⟩ := supply b hb T hT ω hω Φ fixed le
  have hp : IsProbabilityMeasure μ := param ▸ J.parameterLaw
  let C : CoupledPath J P.F ρ ω a :=
    ⟨μ,hp,1,zero_lt_one,by simp [param],ht,time,P.W,P.factor,P.cont,P.source,
      S,P.U,hs,P.auxiliary,hi,hm,P.contract,P.compare,hd⟩
  exact ⟨⟨_,0,δ,A,D,q,a,c,u,N,J,P.F,sc,C,(boundaryMotion S).uncurry,
    P.V,P.Y,Eventually.of_forall P.unit,Eventually.of_forall (fun _ => rfl),
    Eventually.of_forall P.fix,Eventually.of_forall P.product,le_rfl⟩⟩

end LieMemory
