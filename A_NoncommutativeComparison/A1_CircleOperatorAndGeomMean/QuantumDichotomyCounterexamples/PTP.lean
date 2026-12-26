import Base

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace QCert

def PTP {I J : Type} [Fintype I] [Fintype J] (T : Sq I →ₗ[ℂ] Sq J) : Prop :=
  (∀ M, M.PosSemidef → (T M).PosSemidef) ∧ ∀ M, (T M).trace = M.trace

theorem trace_dominates {I : Type} [Fintype I] [DecidableEq I] {M : Sq I}
    (hM : M.PosSemidef) : ((M.trace.re : ℂ) • (1 : Sq I) - M).PosSemidef := by
  have htr : M.trace.re = ∑ i, hM.1.eigenvalues i := by
    rw [hM.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have he : (M.trace.re : ℂ) • (1 : Sq I) = diagonal (fun _ : I => (M.trace.re : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hd : ((M.trace.re : ℂ) • (1 : Sq I) -
      diagonal (RCLike.ofReal ∘ hM.1.eigenvalues)).PosSemidef := by
    rw [he, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    apply Complex.real_le_real.mpr
    rw [htr]
    exact Finset.single_le_sum (f := hM.1.eigenvalues) (fun j _ => hM.eigenvalues_nonneg j)
      (Finset.mem_univ i)
  have hu : (Unitary.conjStarAlgAut ℂ _ hM.1.eigenvectorUnitary
      ((M.trace.re : ℂ) • (1 : Sq I) - diagonal (RCLike.ofReal ∘ hM.1.eigenvalues))).PosSemidef :=
    hd.mul_mul_conjTranspose_same (hM.1.eigenvectorUnitary : Sq I)
  rw [map_sub, map_smul, map_one, ← hM.1.spectral_theorem] at hu
  exact hu

theorem trace_ray {I : Type} [Fintype I] {M : Sq I} (hM : M.PosSemidef) (v : I → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re ≤ M.trace.re * (star v ⬝ᵥ v).re := by
  classical
  have h := (trace_dominates hM).re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ (((M.trace.re : ℂ) • (1 : Sq I) - M) *ᵥ v)).re at h
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  exact sub_nonneg.mp h

theorem tensor_scale (M N : Sq I3) :
    M ⊗ₖ N = (36 : ℂ) • (((6 : ℂ)⁻¹ • M) ⊗ₖ ((6 : ℂ)⁻¹ • N)) := by
  rw [smul_kronecker, kronecker_smul, smul_smul, smul_smul]
  norm_num

theorem pencil_image (T : Sq I9 →ₗ[ℂ] Sq I9) (hr : T XR = YR) (hs : T XS = YS) :
    T HX = HY := by
  have hx : HX = (36 : ℂ) • XR - (8 : ℂ) • ((36 : ℂ) • XS) := by
    simp only [HX, XR, XS, R, S, transpose_smul, ← tensor_scale]
  have hy : HY = (36 : ℂ) • YR - (8 : ℂ) • ((36 : ℂ) • YS) := by
    simp only [HY, YR, YS, R, S, transpose_smul, ← tensor_scale]
  rw [hx, hy, map_sub, map_smul, map_smul, map_smul, hr, hs]

theorem obstruction {P : Sq I9} {v : I9 → ℂ} (pp : P.PosSemidef)
    (upper : (P - HX).PosSemidef)
    (gap : P.trace.re * (star v ⬝ᵥ v).re < (star v ⬝ᵥ HY.mulVec v).re) :
    ¬ ∃ T : Sq I9 →ₗ[ℂ] Sq I9, PTP T ∧ T XR = YR ∧ T XS = YS := by
  rintro ⟨T, hT, hr, hs⟩
  have bound := trace_ray (hT.1 P pp) v
  rw [hT.2 P] at bound
  have h := hT.1 _ upper
  rw [map_sub, pencil_image T hr hs] at h
  have hu := h.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ ((T P - HY) *ᵥ v)).re at hu
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hu
  exact (not_lt_of_ge ((sub_nonneg.mp hu).trans bound)) gap

end QCert

#print axioms QCert.PTP
#print axioms QCert.trace_dominates
#print axioms QCert.trace_ray
#print axioms QCert.tensor_scale
#print axioms QCert.pencil_image
#print axioms QCert.obstruction
