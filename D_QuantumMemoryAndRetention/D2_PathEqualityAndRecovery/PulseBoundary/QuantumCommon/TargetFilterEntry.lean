import QuantumCommon.TargetFilter
import QuantumCommon.WaveFar

/-! Entrywise bounds obtained from the filtered Gram matrix. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F]

theorem target_filter_norm (M : Matrix F F ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hk : Mᴴ * M ≤ ((L^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ)) (x : F → ℂ) :
    waveNorm (M *ᵥ x) ≤ L * waveNorm x := by
  have ht := (Complex.nonneg_iff.mp
    ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at ht
  apply le_of_sq_le_sq _ (mul_nonneg hl (waveNorm_nonneg _))
  rw [waveNorm_inner, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    mul_pow, waveNorm_inner]
  exact sub_nonneg.mp ht

private theorem entry_le (M : Matrix F F ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hk : Mᴴ * M ≤ ((L^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ)) (i j : F) :
    ‖M i j‖ ≤ L := by
  let v : F → ℂ := Pi.single j 1
  have hv : waveNorm v = 1 := by
    have hv' : waveNorm v ^ 2 = 1 := by
      rw [waveNorm_sq, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [v]
      · intro k _ hk
        simp [v, hk]
    exact (sq_eq_one_iff.mp hv').resolve_right (by linarith [waveNorm_nonneg v])
  have hm := target_filter_norm M hl hk v
  rw [hv, mul_one] at hm
  refine le_trans ?_ hm
  apply le_of_sq_le_sq _ (waveNorm_nonneg _)
  rw [waveNorm_sq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ‖(M *ᵥ v) k‖^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  simp [v, Matrix.mulVec_single]

variable {c s A B E : ℝ}

theorem target_filter_gram (h : ℕ)
    (hk : (targetFilter c s A B)ᴴ * targetFilter c s A B ≤
      (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    let M := targetD A h * spinMatrix c s h * targetD B h
    Mᴴ * M ≤ ((exp (-E*h)^2 : ℝ) : ℂ) • (1 : Matrix (Fin (h+1)) (Fin (h+1)) ℂ) := by
  have h₁ := target_filter_order h hk
  rw [target_filter_sym, show -2*E*(h:ℝ) = -E*h + -E*h by ring, exp_add, ← sq] at h₁
  exact h₁

theorem target_filter_entry (h i j : ℕ)
    (hk : (targetFilter c s A B)ᴴ * targetFilter c s A B ≤
      (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    |spinEntry c s h i j| ≤ exp (A*i+B*j-E*h) := by
  by_cases hi : i ≤ h
  · by_cases hj : j ≤ h
    · have hm := entry_le _ (exp_pos _).le (target_filter_gram h hk)
        ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
      simp only [targetD, Matrix.mul_diagonal, Matrix.diagonal_mul, spinMatrix, Matrix.of_apply,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hm
      apply (mul_le_mul_iff_right₀ (exp_pos (-A*i))).mp
      apply (mul_le_mul_iff_left₀ (exp_pos (-B*j))).mp
      refine hm.trans_eq ?_
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    · simp [spinEntry, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj), (exp_pos _).le]
  · simp [spinEntry, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi), (exp_pos _).le]

end QuantumCommon
