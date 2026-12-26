import QuantumCommon.GapMoment

/-! A two-term factorization with matching squared lengths on both sides. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {E : Type} [Fintype E] {u v : E → ℂ} {a b : ℂ}

private theorem shear_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem shear_norm (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∑ i, ‖b * v i + ((a - b) * (star u ⬝ᵥ v) / 2) * u i‖ ^ 2 =
      1 - ‖star u ⬝ᵥ v‖ ^ 2 * ‖a - b‖ ^ 2 / 4 := by
  let h := star u ⬝ᵥ v
  let d := (a - b) * h / 2
  have hca : star a * a = 1 := by rw [shear_sq, ha, one_pow, Complex.ofReal_one]
  have hcb : star b * b = 1 := by rw [shear_sq, hb, one_pow, Complex.ofReal_one]
  have hrev : star v ⬝ᵥ u = star h := by
    unfold h
    exact star_dotProduct v u
  have hu' : star u ⬝ᵥ u = 1 := by rw [star_dotProduct_self_eq_sum_norm_sq,hu,Complex.ofReal_one]
  have hv' : star v ⬝ᵥ v = 1 := by rw [star_dotProduct_self_eq_sum_norm_sq,hv,Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_mul, ← shear_sq, ← shear_sq]
  calc
    _ = ∑ i, (star b * b * (star (v i) * v i) + star d * d * (star (u i) * u i) +
          star b * d * (star (v i) * u i) + star d * b * (star (u i) * v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change ((‖b * v i + d * u i‖ ^ 2 : ℝ) : ℂ) = _
      rw [← shear_sq,star_add,star_mul,star_mul]
      ring
    _ = star b * b + star d * d + star b * d * star h + star d * b * h := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change star b * b * (star v ⬝ᵥ v) + star d * d * (star u ⬝ᵥ u) +
        star b * d * (star v ⬝ᵥ u) + star d * b * h = _
      rw [hu',hv',hrev,mul_one,mul_one]
    _ = _ := by
      change _ = 1 - star h * h * (star (a-b) * (a-b)) / ((4:ℝ):ℂ)
      dsimp only [d]
      simp only [star_div₀, star_mul, star_sub, star_ofNat, Complex.ofReal_ofNat]
      linear_combination (star h * h / 2) * hca + (1 - star h * h / 2) * hcb

/-- Redistribute a mixed term between two outer products. Each side has
the same reduction, controlled by overlap and phase separation. -/
theorem gap_shear (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ x₁ x₂ y₁ y₂ : E → ℂ,
      vecMulVec x₁ (star y₁) + vecMulVec x₂ (star y₂) = a • vecProj u + b • vecProj v ∧
      (∑ i, ‖x₁ i‖ ^ 2) + (∑ i, ‖x₂ i‖ ^ 2) = 2 - ‖star u ⬝ᵥ v‖ ^ 2 * ‖a - b‖ ^ 2 / 4 ∧
      (∑ i, ‖y₁ i‖ ^ 2) + (∑ i, ‖y₂ i‖ ^ 2) = 2 - ‖star u ⬝ᵥ v‖ ^ 2 * ‖a - b‖ ^ 2 / 4 := by
  refine ⟨u,fun i => b * v i + ((a-b) * (star u ⬝ᵥ v) / 2) * u i,
    fun i => star a * u i + ((star b - star a) * (star v ⬝ᵥ u) / 2) * v i, v, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Pi.star_apply, vecProj_apply, star_add, star_mul, star_div₀, star_sub, star_star,
      star_ofNat]
    rw [← star_dotProduct u v]
    ring
  · rw [hu,shear_norm hu hv ha hb]
    ring
  · have h := shear_norm hv hu (a := star b) (b := star a)
      (by rw [norm_star,hb]) (by rw [norm_star,ha])
    have he : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
      exact star_dotProduct v u
    rw [h,hv,he,norm_star,← star_sub,norm_star,norm_sub_rev b a]
    ring

end QuantumCommon
