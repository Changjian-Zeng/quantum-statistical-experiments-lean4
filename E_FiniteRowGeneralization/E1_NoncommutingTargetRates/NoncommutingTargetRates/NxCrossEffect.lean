import NxCrossState

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I

open WithLp

omit [DecidableEq I] in
theorem cross_word_norm {x : I → ℂ} (hx : star x ⬝ᵥ x = 1) (n : ℕ) :
    ‖toLp 2 (wordVec x n)‖ = 1 := by
  let v : EuclideanSpace ℂ (Fin n → I) := toLp 2 (wordVec x n)
  have h : inner ℂ v v = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact (wordVec_dot x x n).trans (by rw [hx,one_pow])
  rw [inner_self_eq_norm_sq_to_K] at h
  have ht : ‖v‖^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one,Complex.ofReal_pow]
    exact h
  change ‖v‖ = 1
  nlinarith [norm_nonneg v]

theorem cross_unit_bound (M : Sq I) {x y : I → ℂ}
    (hx : ‖toLp 2 x‖ = 1) (hy : ‖toLp 2 y‖ = 1) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ≤ ‖M‖ := by
  have h : star x ⬝ᵥ (M *ᵥ y) = inner ℂ (toLp 2 x) (toLp 2 (M *ᵥ y)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rw [h]
  apply (norm_inner_le_norm _ _).trans
  rw [hx,one_mul]
  have ht := M.l2_opNorm_mulVec (toLp 2 y)
  rwa [hy,mul_one] at ht

theorem cross_effect (F : CPMap R D) {x y : I → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hf : ‖1-F.krausSum‖ < ‖star x ⬝ᵥ y‖^n) :
    ∃ k, star (F.kraus k *ᵥ wordVec x n) ⬝ᵥ (F.kraus k *ᵥ wordVec y n) ≠ 0 := by
  by_contra! h
  have hh := cross_unit_bound (1-F.krausSum) (cross_word_norm hx n) (cross_word_norm hy n)
  have he : (star (wordVec x n) ⬝ᵥ (F.krausSum *ᵥ wordVec y n)) = 0 := by
    rw [CPMap.krausSum,Matrix.sum_mulVec,dotProduct_sum]
    refine sum_eq_zero fun k _ => ?_
    rw [← mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
    exact h k
  rw [sub_mulVec,Matrix.one_mulVec,dotProduct_sub,he,sub_zero,wordVec_dot,norm_pow] at hh
  exact hf.not_ge hh

end NoncommutingTargetRates
