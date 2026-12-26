import QuantumCommon.MeanBlock
import QuantumCommon.MeanTransport

/-! The positive coefficients of a channel in two simultaneous frames.
At the midpoint, equality forces each coefficient to vanish outside its
own likelihood ray. Coordinates null in both inputs are unconstrained. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : I → Sq J} {a b : I → ℝ} {c d : J → ℝ}

def framePost (T : Sq I →ₗ[ℂ] Sq J) (V : Sq I) (W : Sq J) (i : I) : Sq J :=
  W⁻¹ * T (pairField V (fun k => if k = i then 1 else 0)) * (W⁻¹)ᴴ

def frameMix (P : I → Sq J) (a : I → ℝ) : Sq J :=
  ∑ i, (a i : ℂ) • P i

def frameMatched (P : I → Sq J) (a b : I → ℝ) (c d : J → ℝ) : Prop :=
  ∀ i j, a i * d j ≠ b i * c j → ∀ k, P i j k = 0 ∧ P i k j = 0

theorem framePost_psd {T : Sq I →ₗ[ℂ] Sq J} (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (V : Sq I) (W : Sq J) (i : I) : (framePost T V W i).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply hp
  apply pairField_psd
  intro j
  split <;> norm_num

theorem frameMix_iff (T : Sq I →ₗ[ℂ] Sq J) (V : Sq I) {W : Sq J} (hw : IsUnit W)
    (a : I → ℝ) (c : J → ℝ) :
    T (pairField V a) = pairField W c ↔ frameMix (framePost T V W) a = realDiag c := by
  have he : frameMix (framePost T V W) a = W⁻¹ * T (pairField V a) * (W⁻¹)ᴴ := by
    rw [mean_field_decompose V a]
    simp only [frameMix,framePost,map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [he]
  constructor
  · intro h
    rw [h,mean_block_diag_undo hw]
  · intro h
    have e := Matrix.mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp hw)
    have e' : (W⁻¹)ᴴ * Wᴴ = 1 := by rw [← conjTranspose_mul,e,conjTranspose_one]
    change _ = W * realDiag c * Wᴴ
    rw [← h,← Matrix.mul_assoc W,← Matrix.mul_assoc W,e,one_mul,Matrix.mul_assoc,e',mul_one]

omit [DecidableEq I] [Fintype J] in
theorem frameMix_diag (h : frameMix P a = realDiag c) (j : J) :
    ∑ i, a i * (P i j j).re = c j := by
  have e := congrArg (fun X : Sq J => (X j j).re) h
  simpa [frameMix,realDiag,Matrix.sum_apply,Complex.re_sum] using e

omit [Fintype I] [DecidableEq I] in
theorem framePost_null {X : Sq J} (hx : X.PosSemidef) (j : J) (h : (X j j).re = 0) :
    ∀ k, X j k = 0 ∧ X k j = 0 := by
  have h0 : X j j = 0 := Complex.ext h (Complex.nonneg_iff.mp (hx.diag_nonneg (i:=j))).2.symm
  have e : X *ᵥ Pi.single j 1 = 0 := by
    apply hx.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mulVec_single_one]
    simp [dotProduct,Pi.single_apply,h0]
  rw [Matrix.mulVec_single_one] at e
  intro k
  have hk : X k j = 0 := congrFun e k
  refine ⟨?_,hk⟩
  exact (congrArg (fun A : Sq J => A j k) hx.1.eq.symm).trans (by simp [hk])

omit [DecidableEq I] [Fintype J] in
theorem frame_mid_defect (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (h₁ : frameMix P a = realDiag c) (h₂ : frameMix P b = realDiag d)
    (he : frameMix P (fun i => edgeSeg (a i) (b i) (1/2)) =
      realDiag (fun j => edgeSeg (c j) (d j) (1/2))) (j : J) :
    ∑ i, (√(a i) * √(d j) - √(b i) * √(c j))^2 * (P i j j).re = 0 := by
  have e := frameMix_diag he j
  simp only [mean_block_half (ha _) (hb _),mean_block_half (hc _) (hd _)] at e
  have term (i : I) : (√(a i) * √(d j) - √(b i) * √(c j))^2 * (P i j j).re =
      d j * (a i * (P i j j).re) + c j * (b i * (P i j j).re) -
      2 * (√(c j) * √(d j)) * (√(a i) * √(b i) * (P i j j).re) := by
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i),
      Real.sq_sqrt (hc j),Real.sq_sqrt (hd j)]
    ring
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    frameMix_diag h₁ j,frameMix_diag h₂ j,e]
  rw [mul_assoc 2,← sq,mul_pow,Real.sq_sqrt (hc j),Real.sq_sqrt (hd j)]
  ring

omit [DecidableEq I] in
theorem frame_mid_matched (hp : ∀ i, (P i).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (h₁ : frameMix P a = realDiag c) (h₂ : frameMix P b = realDiag d)
    (he : frameMix P (fun i => edgeSeg (a i) (b i) (1/2)) =
      realDiag (fun j => edgeSeg (c j) (d j) (1/2))) : frameMatched P a b c d := by
  intro i j hij
  apply framePost_null (hp i) j
  have e := frame_mid_defect ha hb hc hd h₁ h₂ he j
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sq_nonneg _)
    (Complex.nonneg_iff.mp ((hp k).diag_nonneg (i:=j))).1)).mp e i (Finset.mem_univ i)
  apply (mul_eq_zero.mp z).resolve_left
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro h
  apply hij
  have h' := congrArg (fun u : ℝ => u^2) h
  simpa only [mul_pow,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i),
    Real.sq_sqrt (hc j),Real.sq_sqrt (hd j)] using h'

end QuantumCommon
