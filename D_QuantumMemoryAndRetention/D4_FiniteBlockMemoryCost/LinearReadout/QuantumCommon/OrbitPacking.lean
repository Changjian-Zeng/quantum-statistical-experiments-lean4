import QuantumCommon.OrbitCap
import QuantumCommon.OrbitSplit
import QuantumCommon.OrbitScalar
import QuantumCommon.OrbitTest

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]

open Real
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def orbitScore (p : I → ℝ) (M : I → Matrix F F ℂ) (X : I → J → Matrix F F ℂ) :=
  ∑ i, p i * ∑ j, (M i * X i j).trace.re

def orbitLeak (p : I → ℝ) (E : J → Matrix F F ℂ) (X : I → J → Matrix F F ℂ) :=
  ∑ i, p i * ∑ j, ((1 - E j) * X i j * (1 - E j)).trace.re

theorem orbit_branch {M : I → Matrix F F ℂ} {p : I → ℝ} {L : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, (M i).PosSemidef)
    (ha : ∑ i, (p i:ℂ) • M i ≤ (L:ℂ) • (1 : Matrix F F ℂ))
    {E : Matrix F F ℂ} (he : E.IsHermitian) (hi : E * E = E) :
    ∑ i, p i * (M i * E).trace.re ≤ L * E.rank := by
  have hs : (∑ i, (p i:ℂ) • M i).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (hm i).smul (by exact_mod_cast hp i)
  have h := orbit_cap_bound he hi hs ha
  simpa only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Labels can carry different amounts of mass and use different subspaces.
Their entire trace profile is fixed before the sampled parameter. -/
theorem orbit_packing {M : I → Matrix F F ℂ} {p : I → ℝ} {L : ℝ}
    {E : J → Matrix F F ℂ} {X : I → J → Matrix F F ℂ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, (M i).PosSemidef) (hm' : ∀ i, M i ≤ 1)
    (ha : ∑ i, (p i:ℂ) • M i ≤ (L:ℂ) • (1 : Matrix F F ℂ))
    (he : ∀ j, (E j).IsHermitian) (hi : ∀ j, E j * E j = E j)
    (hx : ∀ i j, (X i j).PosSemidef) (hq : ∀ j, 0 ≤ q j)
    (ht : ∀ i j, (X i j).trace.re = q j)
    (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    (1-u) * orbitScore p M X ≤ L * (∑ j, q j * (E j).rank) + (1/u-1) * orbitLeak p E X := by
  let C := ∑ i, p i * ∑ j, q j * (M i * E j).trace.re
  have hC : C ≤ L * ∑ j, q j * (E j).rank := by
    unfold C
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (orbit_branch hp hm ha (he j) (hi j)) (hq j)
    rw [Finset.mul_sum] at h
    simpa only [mul_left_comm] using h
  refine le_trans ?_ (add_le_add_left hC _)
  unfold orbitScore orbitLeak C
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm,mul_left_comm (1/u-1),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (orbit_split (he j) (hx i j) (hm i) (hm' i) hu hu').trans
    (add_le_add_left (orbit_cap (he j) (hi j) (hx i j) (hm i) (ht i j)) _)

end QuantumCommon
