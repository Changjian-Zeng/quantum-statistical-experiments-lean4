import SpectralTruncation
import ZeroInterDuality.SpectralCalculus

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory ZeroInterDuality
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d : ℕ}
    {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

theorem retained_form (t : ℝ) (i : I) :
    retainedProjector hx w t i =
      rowBasis hx i * diagonal (fun a => if t ≤ rowLevels hx w i a then (1:ℂ) else 0) *
        (rowBasis hx i)ᴴ := by
  let U := rowBasis hx
  let s := rowLevels hx w
  ext a b
  rw [retainedProjector,groupProjection,retainedFrame,mask,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,sourceColumns,sourceGroup,of_apply]
  let f := fun p : I × Fin d =>
    U p.1 a p.2 * (if p.1 = i then (1:ℂ) else 0) * star (U p.1 b p.2)
  change (∑ p : Above s t, f p.val) = _
  rw [subset_sum (fun p : I × Fin d => t ≤ s p.1 p.2) f,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : t ≤ s i j <;> simp [f,U,s] at h ⊢
  · intro j _ hj
    simp [f,hj]
  simp

theorem retained_positive (t : ℝ) (i : I) : (retainedProjector hx w t i).PosSemidef :=
  (mask_positive _ _).mul_mul_conjTranspose_same _

theorem retained_dominated {t a W s : ℝ} (ha : 0 < a) (hw : 0 < W)
    (hb : W * a ≤ t) (hs : 0 < s) (i : I) (hi : w i ≤ W) :
    (matPosRpow (X i) s -
      ((a^s : ℝ) : ℂ) • retainedProjector hx w t i).PosSemidef := by
  have herm := (hx i).1.isHermitian
  rw [retained_form,matPosRpow,dite_eq_left herm]
  dsimp only [rowBasis]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,← Matrix.mul_sub,
    ← diagonal_smul,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro j
  simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  apply sub_nonneg.mpr
  have h0 := (hx i).1.eigenvalues_nonneg j
  by_cases h : t ≤ rowLevels hx w i j
  · have h1 : W * a ≤ W * herm.eigenvalues j :=
      (hb.trans h).trans (mul_le_mul_of_nonneg_right hi h0)
    have e := le_of_mul_le_mul_left h1 hw
    rw [ite_eq_left h,ite_eq_left (ha.trans_le e),mul_one]
    exact Complex.le_def.mpr ⟨Real.rpow_le_rpow ha.le e hs.le,rfl⟩
  rw [ite_eq_right h,mul_zero]
  exact Complex.nonneg_iff.mpr ⟨by simp only [Complex.ofReal_re]; split; exact Real.rpow_nonneg h0 _; exact le_rfl,rfl⟩

end MultipleDecisions
