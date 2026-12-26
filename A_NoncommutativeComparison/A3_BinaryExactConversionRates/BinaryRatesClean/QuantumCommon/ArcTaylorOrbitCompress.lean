import QuantumCommon.ArcTaylorOrbitLayer

/-! The spectral threshold bounds the compression to an invariant layer. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [DecidableEq I]
  {D : Sq I} {S : StarSubalgebra ℂ (Sq I)} {t : ℝ} {hd : D.PosSemidef}

theorem arcOrbitLayer_compress {X : Matrix I J ℂ}
    (hx : ∀ j, X.col j ∈ arcOrbitLayer S hd t) :
    (Xᴴ * ((t:ℂ) • (1 : Sq I) - D) * X).PosSemidef := by
  let U : Sq I := hd.1.eigenvectorUnitary
  let d := hd.1.eigenvalues
  let b := fun i => max 0 (t - d i)
  have hp : (realDiag b).PosSemidef := mean_block_diag_psd fun i => le_max_left _ _
  have he : D = U * realDiag d * Uᴴ := spec_eq hd.1
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hd.1.eigenvectorUnitary
  have hz (i : I) (j : J) (hi : t < d i) : (Uᴴ * X) i j = 0 :=
    (hx j).2 (U.col i) (arcOrbitHigh_col S hd (s := Set.Ioi t) hi)
  have hm : ((t:ℂ) • (1 : Sq I) - realDiag d) * (Uᴴ * X) = realDiag b * (Uᴴ * X) := by
    ext i j : 1
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.smul_apply,
      realDiag,realDiag,diagonal_mul,diagonal_mul,smul_eq_mul]
    by_cases hi : t < d i
    · rw [hz i j hi]
      simp
    · rw [show b i = t - d i from max_eq_right (sub_nonneg.mpr (le_of_not_gt hi)),
        Complex.ofReal_sub, sub_mul]
  have hf : (t:ℂ) • (1 : Sq I) - D =
      U * ((t:ℂ) • (1 : Sq I) - realDiag d) * Uᴴ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu,← he]
  rw [hf,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hm]
  simpa only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose] using
    hp.conjTranspose_mul_mul_same (Uᴴ * X)

theorem arcOrbitLayer_compress_range [Fintype J] {X : Matrix I J ℂ}
    (hx : LinearMap.range X.mulVecLin ≤ arcOrbitLayer S hd t) :
    (Xᴴ * ((t:ℂ) • (1 : Sq I) - D) * X).PosSemidef := by
  apply arcOrbitLayer_compress (S := S) (hd := hd)
  intro j
  apply hx
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j,rfl⟩

end QuantumCommon
