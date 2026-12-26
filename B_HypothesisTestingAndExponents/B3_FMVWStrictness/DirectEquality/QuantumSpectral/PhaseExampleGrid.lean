import QuantumSpectral.PhaseExampleData
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite phase averages and a rectangular covariance inequality. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

theorem phase_grid (N : ℕ) :
    ∃ p : Fin (N+1) → Circle, ∃ w : Fin (N+1) → ℝ, Prior w ∧
      ∀ k : ℕ, k ≤ N → ∑ i, w i • ((p i : ℂ)^k) = (0:ℂ)^k := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(N+1) : ℂ))
  have hz : IsPrimitiveRoot ζ (N+1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero N)
  have one := hz.norm'_eq_one (Nat.succ_ne_zero N)
  let p (i : Fin (N+1)) : Circle :=
    ⟨ζ ^ i.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_pow,one,one_pow])⟩
  let w (_ : Fin (N+1)) := ((↑(N+1) : ℝ))⁻¹
  have hw : Prior w := by
    refine ⟨fun _ => by unfold w; positivity,?_⟩
    unfold w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  refine ⟨p,w,hw,fun k hk => ?_⟩
  by_cases h : k = 0
  · simp only [h, pow_zero, ← Finset.sum_smul, hw.2, one_smul]
  have ne : ζ ^ k ≠ 1 := by
    intro e
    exact h (hz.pow_inj (Nat.lt_succ_of_le hk) (Nat.succ_pos N) (by rw [pow_zero,e]))
  have cancel : ∑ i : Fin (N+1), (p i : ℂ)^k = 0 := by
    change ∑ i : Fin (N+1), (ζ^i.val)^k = 0
    simp_rw [pow_right_comm ζ _ k]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ζ^k)^j)]
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
    rw [mul_geom_sum, pow_right_comm ζ k, hz.pow_eq_one, one_pow, sub_self]
  unfold w
  rw [← Finset.smul_sum, cancel, smul_zero, zero_pow h]

theorem jensen_matrix {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (w : Fin n → ℝ) (hw : Prior w) (A : Fin n → Matrix I J ℂ) (B : Matrix I J ℂ)
    (avg : ∑ i, w i • A i = B) :
    B * Bᴴ ≤ ∑ i, w i • (A i * (A i)ᴴ) := by
  have cross : ∑ i, w i • (A i * Bᴴ) = B * Bᴴ := by
    simp_rw [← Matrix.smul_mul]
    rw [← Matrix.sum_mul, avg]
  have other : ∑ i, w i • (B * (A i)ᴴ) = B * Bᴴ := by
    simpa only [conjTranspose_sum, conjTranspose_smul, star_trivial,
      conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose cross
  have pos : (∑ i, w i • ((A i - B) * (A i - B)ᴴ)).PosSemidef :=
    posSemidef_sum _ fun i _ => (posSemidef_self_mul_conjTranspose _).smul (hw.1 i)
  rw [Matrix.le_iff]
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
    Finset.sum_sub_distrib, cross, other, ← Finset.sum_smul, hw.2, one_smul,
    sub_self, sub_zero] at pos
  exact pos

end QuantumSpectral
