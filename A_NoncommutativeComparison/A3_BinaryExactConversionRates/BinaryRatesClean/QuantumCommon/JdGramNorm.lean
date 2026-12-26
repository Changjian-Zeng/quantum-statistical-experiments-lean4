import QuantumCommon.JdGramPrivate

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {D H K : Type} [Fintype D] [Fintype H] [Fintype K]

def jdGramSize (x : D → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ D)‖

theorem jdGram_size_nonneg (x : D → ℂ) : 0 ≤ jdGramSize x := norm_nonneg _

theorem jdGram_size_sq (x : D → ℂ) : (star x ⬝ᵥ x).re = (jdGramSize x)^2 := by
  let v : EuclideanSpace ℂ D := WithLp.toLp 2 x
  change (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖^2
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  change (((‖v‖ : ℂ)^2).re) = ‖v‖^2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem jdGram_cauchy (x y : D → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ jdGramSize x * jdGramSize y := by
  let v : EuclideanSpace ℂ D := WithLp.toLp 2 x
  let w : EuclideanSpace ℂ D := WithLp.toLp 2 y
  change ‖star v.ofLp ⬝ᵥ w.ofLp‖ ≤ ‖v‖ * ‖w‖
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact norm_inner_le_norm _ _

theorem jdGram_pull (A : Matrix K D ℂ) (B : Matrix K H ℂ) (x : D → ℂ) (y : H → ℂ) :
    star x ⬝ᵥ ((Aᴴ * B) *ᵥ y) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem jdGram_diag_bound [DecidableEq D] (K₀ : Matrix K D ℂ) {ξ : ℝ} (x : D → ℂ)
    (hk : jdGramSize (K₀ *ᵥ x) ≤ ξ * jdGramSize x) :
    (1-ξ^2) * jdGramSize x ^ 2 ≤ (star x ⬝ᵥ ((1 - K₀ᴴ * K₀) *ᵥ x)).re := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, jdGram_pull,
    jdGram_size_sq, jdGram_size_sq]
  nlinarith [pow_le_pow_left₀ (jdGram_size_nonneg _) hk 2]

theorem jdGram_off_bound (C : Matrix D H ℂ) (L : Matrix K D ℂ) (N : Matrix K H ℂ)
    {ξ ρ : ℝ} (x : D → ℂ) (y : H → ℂ)
    (hl : jdGramSize (L *ᵥ x) ≤ ξ * jdGramSize x)
    (hn : jdGramSize (N *ᵥ y) ≤ ξ * jdGramSize y)
    (hc : ‖star x ⬝ᵥ (C *ᵥ y)‖ ≤ ρ * jdGramSize x * jdGramSize y) :
    ‖star x ⬝ᵥ ((C - Lᴴ * N) *ᵥ y)‖ ≤ (ρ+ξ^2) * jdGramSize x * jdGramSize y := by
  rw [sub_mulVec, dotProduct_sub, jdGram_pull]
  apply (norm_sub_le _ _).trans
  have h := (jdGram_cauchy _ _).trans
    (mul_le_mul hl hn (jdGram_size_nonneg _) ((jdGram_size_nonneg _).trans hl))
  linarith

end QuantumCommon
