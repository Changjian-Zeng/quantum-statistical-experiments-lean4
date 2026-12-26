import OriginExpansion
import TensorVelocity

noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory Filter
open scoped MatrixOrder ComplexOrder Topology Kronecker Matrix.Norms.L2Operator
variable {d n m : ℕ} {Ω α : Type} [Fintype α] [DecidableEq α]
  {S : Ω → ℂ → Space d} {U : Ω → ℂ → Matrix α α ℂ}

def realProduct (n : ℕ) (S : Ω → ℂ → Space d) (U : Ω → ℂ → Matrix α α ℂ)
    (y : Ω) (x : ℝ) := productPath n S U y x

theorem real_product_at (n : ℕ) (hs : normalizedField S) (hu : normalizedField U)
    (y : Ω) : realProduct n S U y 0 = 1 ∧
    HasDerivAt (realProduct n S U y)
      (jointGenerator n (deriv (S y) 0) (deriv (U y) 0)) 0 := by
  constructor
  · simp only [realProduct,productPath,Complex.ofReal_zero,(hs y).1,(hu y).1,
      tensorPowerMat_one,one_kronecker_one]
  exact complex_factor (assisted_derivative n (hs y).1 (hu y).1
    (hs y).2.hasDerivAt (hu y).2.hasDerivAt)

theorem real_velocity (n : ℕ) (hs : normalizedField S) (hu : normalizedField U) :
    twiceAtZero ∘ realProduct n S U = alongGenerator n (doubledField S) (doubledField U) := by
  rw [← field_expansion n hs hu]
  funext y
  have h : HasDerivAt (productPath n S U y)
      (jointGenerator n (deriv (S y) 0) (deriv (U y) 0)) 0 :=
    assisted_derivative n (hs y).1 (hu y).1 (hs y).2.hasDerivAt (hu y).2.hasDerivAt
  rw [Function.comp_apply,twiceAtZero,doubledField,(real_product_at n hs hu y).2.deriv,h.deriv,
    ← Complex.coe_smul,Complex.ofReal_ofNat]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ρ : Space d} {ω : Matrix α α ℂ}
  {Φ : CPTPMap (Word d n × α) (Word d m × α)} {a : ℝ}

theorem real_average (hs : normalizedField S) (hu : normalizedField U)
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (fixed : auxiliaryMarginal (Φ.apply (jointState n ρ ω)) = ω)
    (hi : Integrable (doubledField S) μ)
    (ha : cfc Real.log ρ = (∫ y, doubledField S y ∂μ) + a • (1 : Space d))
    (le : m ≤ n) :
    let D := traceDeficit Φ (jointState n ρ ω) (jointState m ρ ω)
      (twiceAtZero ∘ realProduct m S U) (twiceAtZero ∘ realProduct n S U)
    Integrable D μ ∧ (∫ y, D y ∂μ) = ((n-m:ℕ):ℝ)*a := by
  rw [real_velocity n hs hu,real_velocity m hs hu]
  have hh := common_average (doubledField U) hρ hω fixed hi hi ha rfl le
  exact ⟨hh.1,hh.2.1⟩

end LieMemory
