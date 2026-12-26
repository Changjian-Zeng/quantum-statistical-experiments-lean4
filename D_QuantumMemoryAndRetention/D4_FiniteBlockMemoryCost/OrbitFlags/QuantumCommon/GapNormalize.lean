import QuantumCommon.GapMoment

/-! Simultaneous normalization of two matrix decompositions. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

/-- Normalize the columns of a synthesis matrix and transfer their squared
lengths into the coefficients. The same coordinates realize both rows. -/
theorem gap_normalize {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]
    {U : Matrix E B ℂ} {M : Matrix B E ℂ} {a : B → ℝ}
    (hm : M * U = 1) (ha : ∀ b, 0 < a b) :
    ∃ (V : Matrix E B ℂ) (L : Matrix B E ℂ) (p l : B → ℝ),
      L * V = 1 ∧ (∀ b, ∑ t, ‖V t b‖ ^ 2 = 1) ∧ (∀ b, 0 < p b) ∧
      (∀ x, ∃ y, V *ᵥ y = U *ᵥ x) ∧
      U * Uᴴ = ∑ b, (p b : ℂ) • vecProj (Vᵀ b) ∧
      U * diagonal (fun b => (a b : ℂ)) * Uᴴ =
        ∑ b, ((p b * Real.exp (l b) : ℝ) : ℂ) • vecProj (Vᵀ b) := by
  let p := fun b => ∑ t, ‖U t b‖ ^ 2
  have hp (b) : 0 < p b := by
    have hn : ∃ t, U t b ≠ 0 := by
      by_contra! hz
      have h := congrArg (fun A => A b b) hm
      simp [Matrix.mul_apply,hz] at h
    obtain ⟨t,ht⟩ := hn
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨t, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr ht) 2⟩
  let r := fun b => Real.sqrt (p b)
  have hr (b) : 0 < r b := Real.sqrt_pos.mpr (hp b)
  have hr2 (b) : r b ^ 2 = p b := Real.sq_sqrt (hp b).le
  let R := diagonal (fun b => (r b : ℂ))
  let S := diagonal (fun b => (r b : ℂ)⁻¹)
  have hn (b) : (r b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr b).ne'
  have hsr : S * R = 1 := by unfold S R; rw [diagonal_mul_diagonal]; simp [hn]
  have hrs : R * S = 1 := by unfold R S; rw [diagonal_mul_diagonal]; simp [hn]
  let V := U * S
  have hvr : V * R = U := by
    unfold V
    rw [Matrix.mul_assoc,hsr,Matrix.mul_one]
  have hu (i b) : U i b = V i b * (r b : ℂ) := by
    have h := congrArg (fun A => A i b) hvr.symm
    simpa only [R, Matrix.mul_diagonal] using h
  have hcol (b i j) : U i b * star (U j b) = (p b : ℂ) * (V i b * star (V j b)) := by
    have hs : star (r b : ℂ) = (r b : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [hu i b, hu j b, star_mul, ← hr2, Complex.ofReal_pow, hs]
    ring
  refine ⟨V, R * M, p, fun b => Real.log (a b), ?_, ?_, hp, ?_, ?_, ?_⟩
  · unfold V
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, hm, Matrix.mul_one, hrs]
  · intro b
    have hnorm : ‖(r b : ℂ)‖ = r b := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr b)]
    apply mul_right_cancel₀ (hp b).ne'
    rw [one_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by
      rw [hu t b, norm_mul, hnorm, mul_pow, hr2]
  · exact fun x => ⟨R *ᵥ x, by rw [Matrix.mulVec_mulVec, hvr]⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      vecProj_apply, transpose_apply, conjTranspose_apply, hcol]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
      transpose_apply, Matrix.mul_diagonal, conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Real.exp_log (ha b), Complex.ofReal_mul, mul_right_comm, hcol]
    ring

end QuantumCommon
