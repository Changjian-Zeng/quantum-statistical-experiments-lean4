import QuantumCommon.RiskTotal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem adaptive_sum (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s t H Z : Fin d → Fin d → ℝ) (A B : Fin d → ℝ) (v w : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    (ha : ∑ i, A i ≤ w) (hb : ∑ j, B j ≤ w) (hv : v ≤ ∑ i, A i)
    (hs : ∀ i, (∑ j, if W i j then s i j else 0) ≤ 1/8)
    (ht : ∀ j, (∑ i, if W i j then t i j else 0) ≤ 1/8)
    (hz : ∀ i j, W i j → Z i j ≤ 2 * H i j + 2 * (s i j * A i + t i j * B j))
    (he : ∀ i j, ¬W i j → Z i j = 0) :
    (∑ i, ∑ j, Z i j) + v ≤ 2 * (∑ i, ∑ j, if W i j then H i j else 0) + 3/2 * w := by
  let S i j := if W i j then s i j else 0
  let T i j := if W i j then t i j else 0
  let U i j := if W i j then H i j else 0
  have h₁ : (∑ i, ∑ j, S i j * A i) ≤ 1/8 * (∑ i, A i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hs i) (hA i)
  have h₂ : (∑ i, ∑ j, T i j * B j) ≤ 1/8 * (∑ j, B j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (ht j) (hB j)
  have hp : (∑ i, ∑ j, Z i j) ≤ ∑ i, ∑ j, (2 * U i j + 2 * (S i j * A i + T i j * B j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : W i j
    · simpa only [U,S,T,ite_eq_left h] using hz i j h
    · simp [U,S,T,h,he i j h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  change _ ≤ 2 * (∑ i, ∑ j, U i j) + _
  linarith

end QuantumCommon
