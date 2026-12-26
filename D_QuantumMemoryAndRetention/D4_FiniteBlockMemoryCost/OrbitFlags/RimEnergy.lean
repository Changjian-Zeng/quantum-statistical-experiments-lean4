import OriginExpansion

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {ι ο : Type} [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο]
    {Φ : CPTPMap ι ο}

theorem rim_energy (Φ : CPTPMap ι ο) (X : Matrix ο ο ℂ) (W : Matrix ι ι ℂ) :
    branchEnergy Φ (fun j => X * Φ.kraus j * W) =
      (X * Φ.apply (W * Wᴴ) * Xᴴ).trace.re := by
  unfold branchEnergy
  simp only [← square_trace,← Complex.re_sum,← trace_sum,CPTPMap.apply,CPMap.apply,
    Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]

theorem rim_left (Φ : CPTPMap ι ο) {R : Matrix ι ι ℂ} (hr : IsFaithfulState R)
    {X : Matrix ο ο ℂ} {W : Matrix ι ι ℂ} (hx : Xᴴ * X = 1) (hw : W * Wᴴ = R) :
    branchEnergy Φ (fun j => X * Φ.kraus j * W) = 1 := by
  rw [rim_energy,hw,trace_mul_comm,← Matrix.mul_assoc,hx,Matrix.one_mul,Φ.apply_trace,hr.2,
    Complex.one_re]

theorem rim_right (Φ : CPTPMap ι ο) {P : Matrix ο ο ℂ} {W : Matrix ι ι ℂ}
    {M N Y : Matrix ο ο ℂ} (hy : IsFaithfulState Y)
    (hp : P * Pᴴ = Y) (hn : N * M = 1) (hc : Φ.apply (W * Wᴴ) ≤ M * Mᴴ) :
    branchEnergy Φ (fun j => P * N * Φ.kraus j * W) ≤ 1 := by
  let X := P * N
  have h : X * (M * Mᴴ) * Xᴴ = Y := by
    have hx : X * M = P := by rw [show X = P * N from rfl,Matrix.mul_assoc,hn,Matrix.mul_one]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,hx,hp]
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hc)).mul_mul_conjTranspose_same X
  rw [Matrix.mul_sub,Matrix.sub_mul,h] at hs
  have ht := (Complex.nonneg_iff.mp hs.trace_nonneg).1
  rw [trace_sub,hy.2,Complex.sub_re,Complex.one_re] at ht
  rw [rim_energy]
  exact sub_nonneg.mp ht

theorem branch_pair_le_one {R : Matrix ι ι ℂ} (hR : IsFaithfulState R)
    {G : Fin Φ.krausLen → Matrix ο ι ℂ} (h : branchEnergy Φ G ≤ 1) :
    originPair Φ (CFC.sqrt R) G ≤ 1 := by
  let V (j : Fin Φ.krausLen) := Φ.kraus j * CFC.sqrt R
  have hh : 0 ≤ ∑ j, ‖G j - V j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [difference_square,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hv := origin_norm Φ hR
  unfold originPair at hv
  unfold branchEnergy at h
  simp only [← square_trace] at h
  unfold originPair
  unfold V at hh
  linarith only [hh,h,hv]

end LieMemory
