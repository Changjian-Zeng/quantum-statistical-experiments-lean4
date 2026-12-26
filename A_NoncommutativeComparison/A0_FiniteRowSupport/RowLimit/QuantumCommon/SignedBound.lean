import QuantumCommon.SignedSpan

/-! Dilution of a signed decomposition and the word-coordinate identification. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Convert a signed difference into two realizable effects with a common remainder. -/
theorem signed_scale {ι ο τ : Type} [Fintype ι] [Fintype ο] [DecidableEq ι]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {P N : Matrix ι ι ℂ}
    (hp : Realized X Y P) (hn : Realized X Y N) (he : P - N = 1) :
    ∃ (l : ℕ) (G : Matrix ι ι ℂ), 0 < l ∧ G.PosSemidef ∧
      Realized X Y (1 - G) ∧ Realized X Y (G + (l : ℂ) • (1 - G)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖N‖
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (norm_nonneg _) hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk0)
  have hb : N ≤ (k : Matrix ι ι ℂ) :=
    (CStarAlgebra.norm_le_natCast_iff_of_nonneg N k hn.psd.nonneg).mp hk.le
  let F := (k : ℂ)⁻¹ • N
  have hf : Realized X Y F := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hn.scale (inv_nonneg.mpr hk0.le)
  have hgf : (1 - F).PosSemidef := by
    have hb' := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)
    have hx : 0 ≤ (k : ℂ)⁻¹ := by
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
        (Complex.zero_le_real.mpr (inv_nonneg.mpr hk0.le))
    have hkc : (k : Matrix ι ι ℂ) = (k : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
    have h := hb'.smul hx
    rwa [hkc, smul_sub, inv_smul_smul₀ hkC] at h
  refine ⟨k+1, 1 - F, Nat.succ_pos k, hgf, ?_, ?_⟩
  · rwa [sub_sub_cancel]
  · have hkn : (k : ℂ) • F = N := smul_inv_smul₀ hkC _
    rw [sub_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul, hkn,
      ← add_assoc, sub_add_eq_add_sub, sub_add_cancel, ← sub_eq_iff_eq_add.mp he]
    exact hp

/-- Identify the coordinates of a tensor of blocks with a single word. -/
def flatWord (ι : Type) (l b : ℕ) : (Fin (l*b) → ι) ≃ (Fin l → Fin b → ι) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ι)).trans (Equiv.curry _ _ _)

theorem tensor_flatten {ι : Type} (A : Matrix ι ι ℂ) (l b : ℕ) :
    tensorPowerMat A (l*b) =
      (tensorPowerMat (tensorPowerMat A b) l).submatrix (flatWord ι l b) (flatWord ι l b) := by
  ext x y
  have h := (finProdFinEquiv : Fin l × Fin b ≃ Fin (l*b)).prod_comp
    (fun t => A (x t) (y t))
  rw [Fintype.prod_prod_type] at h
  exact h.symm

end QuantumCommon
