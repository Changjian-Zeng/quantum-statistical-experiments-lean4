import QuantumCommon.PairColumn
import QuantumCommon.PrefixEnergy

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] {O : Type}

def branchLaw (x : Fin d → F → ℂ) (p : Fin d → ℝ) (L : Matrix O F ℂ) (t : O) : ℝ :=
  ∑ i, p i * ‖(L *ᵥ x i) t‖^2

theorem pair_output (v w z : F → ℂ) (V : Matrix O (Fin 2) ℂ) (t : O) :
    ((V * pairBranch v w δ c) *ᵥ z) t = (Real.sqrt δ:ℂ) *
      ((V * pairColumn δ c) t 0 * (star v ⬝ᵥ z) +
       (V * pairColumn δ c) t 1 * (star w ⬝ᵥ z)) := by
  have he (j : Fin 2) :
      (pairBranch v w δ c *ᵥ z) j = (Real.sqrt δ:ℂ) *
        (pairColumn δ c j 0 * (star v ⬝ᵥ z) + pairColumn δ c j 1 * (star w ⬝ᵥ z)) := by
    simp only [pairBranch, Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.star_apply,
      Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Matrix.mulVec_mulVec]
  change (∑ j, V t j * (pairBranch v w δ c *ᵥ z) j) = _
  simp only [he,Matrix.mul_apply,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_output_le (v w z : F → ℂ) (V : Matrix O (Fin 2) ℂ) (t : O) (hd : 0 ≤ δ) :
    ‖((V * pairBranch v w δ c) *ᵥ z) t‖^2 ≤ 2*δ *
      (‖star v ⬝ᵥ z‖^2 * ‖(V * pairColumn δ c) t 0‖^2 +
       ‖star w ⬝ᵥ z‖^2 * ‖(V * pairColumn δ c) t 1‖^2) := by
  have hs (a b : ℂ) : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    linarith [sq_nonneg (‖a‖ - ‖b‖)]
  rw [pair_output,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hd]
  refine le_trans (mul_le_mul_of_nonneg_left (hs _ _) hd) ?_
  simp only [norm_mul]
  exact le_of_eq (by ring)

theorem pair_energy (v w : F → ℂ) (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (V : Matrix O (Fin 2) ℂ) (hd : 0 ≤ δ) (hp : ∀ i, 0 ≤ p i) {m n : ℝ}
    (hm : prefixEnergy x p v ≤ m) (hn : prefixEnergy x p w ≤ n) (t : O) :
    branchLaw x p (V * pairBranch v w δ c) t ≤ 2*δ *
      (m * ‖(V * pairColumn δ c) t 0‖^2 + n * ‖(V * pairColumn δ c) t 1‖^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _))) (by positivity : 0 ≤ 2*δ))
  unfold branchLaw prefixEnergy
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (pair_output_le (c := c) v w (x i) V t hd) (hp i)).trans_eq
    (by ring)

end QuantumCommon
