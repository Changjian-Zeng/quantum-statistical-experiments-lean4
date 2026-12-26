import QuantumCommon.MeanData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Positivity, superadditivity, monotonicity and the arithmetic upper bound
for the geometric mean with the common-support endpoint convention. -/

namespace QuantumCommon

open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] [DecidableEq I] {A B C D M N P : Sq I} {s : ℝ}

theorem indexMean_psd (h : HasMean A B s M) : M.PosSemidef := by
  obtain ⟨V,a,b,_,_,_,_,_,rfl⟩ := h
  exact operatorPath_psd V a b s

private def indexBlockSum (I : Type) : Sq (I ⊕ I) →ₗ[ℂ] Sq I where
  toFun X := X.submatrix Sum.inl Sum.inl + X.submatrix Sum.inr Sum.inr
  map_add' X Y := by
    ext i j
    simp
    abel
  map_smul' z X := by
    ext i j
    simp [mul_add]

omit [Fintype I] [DecidableEq I] in
private theorem indexBlockSum_apply (X Y : Sq I) : indexBlockSum I (blk X Y) = X + Y := by
  ext i j
  rfl

/-- Applying a positive map to a direct sum gives superadditivity. -/
theorem indexMean_superadd (h : HasMean A B s M) (g : HasMean C D s N)
    (p : HasMean (A+C) (B+D) s P) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (P - (M+N)).PosSemidef := by
  have hp (X : Sq (I ⊕ I)) (hx : X.PosSemidef) : (indexBlockSum I X).PosSemidef :=
    (hx.submatrix Sum.inl).add (hx.submatrix Sum.inr)
  rw [← indexBlockSum_apply,← indexBlockSum_apply B D] at p
  have he := hasMean_data (indexBlockSum I) hp (hasMean_directSum h g) p hs
  rwa [indexBlockSum_apply] at he

theorem indexMean_mono (h : HasMean A B s M) (g : HasMean C D s N)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ha : (C-A).PosSemidef) (hb : (D-B).PosSemidef) :
    (N-M).PosSemidef := by
  obtain ⟨P,hp⟩ := hasMean_exists ha hb s
  have hsum : HasMean (A+(C-A)) (B+(D-B)) s N := by
    rwa [add_sub_cancel,add_sub_cancel]
  have he := (indexMean_superadd h hp hsum hs).add (indexMean_psd hp)
  rwa [← sub_sub,sub_add_cancel] at he

private theorem indexMean_edge_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : edgeSeg x y s ≤ (1-s)*x + s*y := by
  unfold edgeSeg
  split
  · next h =>
    have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log (y/x)))
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      Real.exp_zero,Real.exp_log (div_pos h.2 h.1)] at he
    refine (mul_le_mul_of_nonneg_left he hx).trans_eq ?_
    rw [mul_add,mul_left_comm x s,mul_div_cancel₀ _ h.1.ne']
    ring
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hx) (mul_nonneg hs.1 hy)

/-- The arithmetic upper bound holds in matrix order, even at singular endpoints. -/
theorem indexMean_upper (h : HasMean A B s M) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (((1-s:ℝ):ℂ) • A + (s:ℂ) • B - M).PosSemidef := by
  obtain ⟨V,a,b,_,ha,hb,rfl,rfl,rfl⟩ := h
  unfold operatorPath pairField
  have hsml (z : ℂ) (P : Sq I) : z • (V * P * Vᴴ) = V * (z • P) * Vᴴ := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [hsml,hsml,← Matrix.add_mul,← Matrix.sub_mul,← Matrix.mul_add,← Matrix.mul_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [← diagonal_smul,← diagonal_smul,diagonal_add,diagonal_sub,posSemidef_diagonal_iff]
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (indexMean_edge_upper (ha i) (hb i) hs),rfl⟩

end QuantumCommon
