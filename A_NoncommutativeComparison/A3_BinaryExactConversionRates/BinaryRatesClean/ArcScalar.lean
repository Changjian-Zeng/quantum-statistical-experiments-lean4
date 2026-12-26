import LayerConclusion
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

open Polynomial
def arcSum (k : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, Polynomial.X ^ (j+1)

theorem arc_eval (k : ℕ) (z : ℂ) :
    (arcSum k).eval z = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, z^(j+1) := by
  simp [arcSum,Polynomial.eval_finsetSum]

theorem arc_size (k : ℕ) (z : ℂ) (h : ‖z‖ = 1) : ‖(arcSum k).eval z‖ ≤ (k:ℝ)^2 := by
  rw [arc_eval]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range k, (k:ℝ) := Finset.sum_le_sum fun i hi => by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_pow,h,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (Finset.mem_range.mp hi).le
    _ = _ := by simp [sq]

theorem arc_formula (k : ℕ) (z : ℂ) (h : ‖z‖ = 1) :
    (arcSum k).eval z * (‖z-1‖^2 : ℝ) = (z-1)*k + (1-z^k) := by
  have e : ∀ i : ℕ, (∑ j ∈ Finset.range i, z^(j+1)) * (z-1) = (z^i-1) * z := by
    intro i
    simp only [pow_succ,← Finset.sum_mul]
    rw [mul_right_comm,geom_sum_mul]
  have b : (arcSum k).eval z * (z-1) = ((∑ i ∈ Finset.range k,z^i)-k) * z := by
    rw [arc_eval,Finset.sum_mul]
    simp only [e,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
  have hz : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  have t : ((‖z-1‖^2 : ℝ) : ℂ) = (z-1)*star (z-1) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [t,← mul_assoc,b,mul_assoc,star_sub,star_one,mul_sub,hz,mul_one]
  linear_combination -(geom_sum_mul z k)

end NearForms
#print axioms NearForms.arcSum
#print axioms NearForms.arc_eval
#print axioms NearForms.arc_size
#print axioms NearForms.arc_formula
