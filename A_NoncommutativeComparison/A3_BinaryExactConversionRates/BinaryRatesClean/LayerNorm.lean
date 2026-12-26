import LayerAtom
import Mathlib.Analysis.LocallyConvex.HahnBanach
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology


variable {I : Type}

def sumWeight (t : I → ℝ) (x : I →₀ ℂ) := x.sum fun i z => ‖z‖ * t i

theorem sumWeight_on {x : I →₀ ℂ} {s : Finset I} (h : x.support ⊆ s) (t : I → ℝ) :
    sumWeight t x = ∑ i ∈ s, ‖x i‖ * t i :=
  Finsupp.sum_of_support_subset x h _ (by simp)

def formWeight (t : I → ℝ) (hp : ∀ i, 0 ≤ t i) : Seminorm ℂ (I →₀ ℂ) :=
  Seminorm.of (sumWeight t) (by
    classical
    intro x y
    rw [sumWeight_on (Finsupp.support_add (g₁:=x) (g₂:=y)),
      sumWeight_on (Finset.subset_union_left (s₁:=x.support) (s₂:=y.support)),
      sumWeight_on (Finset.subset_union_right (s₁:=x.support) (s₂:=y.support)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finsupp.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hp _)) (by
    intro a x
    rw [sumWeight_on (x:=a • x) Finsupp.support_smul,sumWeight_on (x:=x) (Finset.Subset.refl _)]
    simp only [Finsupp.smul_apply,smul_eq_mul,norm_mul,mul_assoc,Finset.mul_sum])

theorem formWeight_single (t : I → ℝ) (hp : ∀ i, 0 ≤ t i) (i : I) :
    formWeight t hp (Finsupp.single i 1) = t i := by
  change sumWeight t _ = _
  rw [sumWeight,Finsupp.sum_single_index (by simp),norm_one,one_mul]
end NearForms
#print axioms NearForms.sumWeight
#print axioms NearForms.sumWeight_on
#print axioms NearForms.formWeight
#print axioms NearForms.formWeight_single
