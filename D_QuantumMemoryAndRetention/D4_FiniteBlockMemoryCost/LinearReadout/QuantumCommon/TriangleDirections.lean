import QuantumCommon.TriangleNormalize

/-! Unit representatives and their overlap before the two-dimensional readout. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

theorem triangle_directions (X L : Matrix (Fin d) (Fin d) ℂ) (p : Fin d → ℝ)
    (hL : L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ht : ∀ i j, i < j → L i j = 0) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p)
    (hn : ∀ i, (32/33:ℝ)^2 ≤ ∑ t, ‖(X * Lᴴ) t i‖^2 ∧
      ∑ t, ‖(X * Lᴴ) t i‖^2 ≤ (32/31:ℝ)^2) :
    ∃ (v : Fin d → Fin d → ℂ) (g : Fin d → ℝ),
      (∀ i, (X * Lᴴ)ᵀ i = (g i:ℂ) • v i) ∧ (∀ i, 32/33 ≤ g i) ∧
      (∀ i, g i ≤ 32/31) ∧ (∀ i, ∑ t, ‖v i t‖^2 = 1) ∧
      (∑ i, (p i:ℂ) • vecProj (v i)) ≤ (2:ℂ) • ∑ i, (p i:ℂ) • vecProj (Xᵀ i) := by
  let g := fun i => Real.sqrt (∑ t, ‖(X * Lᴴ) t i‖^2)
  have hl (i) : 32/33 ≤ g i := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 32/33)] using Real.sqrt_le_sqrt (hn i).1
  have hh (i) : g i ≤ 32/31 := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 32/31)] using Real.sqrt_le_sqrt (hn i).2
  have hg (i) : 0 < g i := lt_of_lt_of_le (by norm_num) (hl i)
  let v := fun i => (g i:ℂ)⁻¹ • (X * Lᴴ)ᵀ i
  have hv (i) : (X * Lᴴ)ᵀ i = (g i:ℂ) • v i := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (hg i).ne'), one_smul]
  refine ⟨v,g,hv,hl,hh,?_,triangle_normalized X L p v g hL ht hp hs hv hl⟩
  intro i
  have hg2 : (g i)^2 = ∑ t, ‖(X * Lᴴ) t i‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply mul_left_cancel₀ (pow_ne_zero 2 (hg i).ne')
  rw [mul_one, Finset.mul_sum]
  have he (t) : (X * Lᴴ) t i = (g i:ℂ) * v i t := congrFun (hv i) t
  symm
  calc
    _ = ∑ t, ‖(X * Lᴴ) t i‖^2 := hg2
    _ = _ := Finset.sum_congr rfl fun t _ => by
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hg i), mul_pow]

theorem triangle_overlap (X Y L R : Matrix (Fin d) (Fin d) ℂ)
    (v z : Fin d → Fin d → ℂ) (g f : Fin d → ℝ)
    (hv : ∀ i, (X * Lᴴ)ᵀ i = (g i:ℂ) • v i)
    (hz : ∀ i, (Y * Rᴴ)ᵀ i = (f i:ℂ) • z i)
    (hgl : ∀ i, 32/33 ≤ g i) (hgh : ∀ i, g i ≤ 32/31)
    (hfl : ∀ i, 32/33 ≤ f i) (hfh : ∀ i, f i ≤ 32/31) (i j : Fin d) :
    ‖(L * (Xᴴ * Y) * Rᴴ) i j‖ ≤ 2 * ‖star (v i) ⬝ᵥ z j‖ := by
  have he : L * (Xᴴ * Y) * Rᴴ = (X * Lᴴ)ᴴ * (Y * Rᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  change ‖star ((X * Lᴴ)ᵀ i) ⬝ᵥ (Y * Rᴴ)ᵀ j‖ ≤ _
  rw [hv, hz, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (hgl i)),
    abs_of_nonneg (le_trans (by norm_num) (hfl j)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul (hgh i) (hfh j) (le_trans (by norm_num) (hfl j))
    (by norm_num)).trans (by norm_num)

end QuantumCommon
