import QuantumCommon.MeanBlockBase
import QuantumCommon.MeanBlockDiag
import QuantumCommon.MeanBlockSquare

/-! The half-order operator is the largest Hermitian cross block.
No invertibility or prior support condition on either input is needed. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I : Type} [Fintype I] [DecidableEq I] {A B X M V : Sq I} {a b : I → ℝ}

theorem mean_block_support (ha : ∀ i, 0 ≤ a i)
    (hp : (fromBlocks (realDiag a) X X B).PosSemidef) :
    X * realDiag (fun i => √(a i) * (√(a i))⁻¹) = X := by
  ext i j
  rw [realDiag,Matrix.mul_diagonal]
  rcases (ha j).eq_or_lt with hj|hj
  · have he := mean_block_support_col hp j (by simp [realDiag,← hj]) i
    rw [he,zero_mul]
  · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hj).ne',Complex.ofReal_one,mul_one]

theorem mean_block_diagonal (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : X.IsHermitian) (hp : (fromBlocks (realDiag a) X X (realDiag b)).PosSemidef) :
    (realDiag (fun i => edgeSeg (a i) (b i) (1/2)) - X).PosSemidef := by
  let R := realDiag (fun i => √(a i))
  let S := realDiag (fun i => (√(a i))⁻¹)
  let P := realDiag (fun i => √(a i) * (√(a i))⁻¹)
  let D := realDiag (fun i => (√(a i))⁻¹ * √(b i))
  let Y := S*X*S
  obtain ⟨hr,hS,hd,hrs,hsr,hsp,hsa,hsb,hrd⟩ := mean_block_coords ha hb
  have hy : Y.IsHermitian := by
    unfold Y
    change (S * X * S)ᴴ = S * X * S
    rw [conjTranspose_mul,conjTranspose_mul,hS.eq,hx.eq,Matrix.mul_assoc]
  have hp' : (fromBlocks P Y Y (D*D)).PosSemidef := by
    have hh := mean_block_congr hp S
    rw [hS.eq,hsa,hsb] at hh
    exact hh
  have hyp : Y*P = Y := by unfold Y; rw [Matrix.mul_assoc,hsp]
  have hsq := mean_block_schur hy hp' hyp
  have hbound := mean_block_square hd hy hsq
  have hxp : X*P = X := mean_block_support ha hp
  have hpx : P*X = X := by
    have hh := congrArg Matrix.conjTranspose hxp
    have hP : Pᴴ = P := by unfold P; rw [← hrs,conjTranspose_mul,hS.eq,hr.eq,hsr,hrs]
    rwa [conjTranspose_mul,hP,hx.eq] at hh
  have hback : R*Y*R = X := by
    unfold Y
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hrs,hpx,Matrix.mul_assoc,hsr,hxp]
  have hfinal := hbound.mul_mul_conjTranspose_same R
  rwa [hr.eq,Matrix.mul_sub,Matrix.sub_mul,hrd,hback] at hfinal

theorem mean_block_diag_undo (hv : IsUnit V) (a : I → ℝ) :
    V⁻¹ * pairField V a * (V⁻¹)ᴴ = realDiag a := by
  have h := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hv)
  have hh : Vᴴ * (V⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul,h,conjTranspose_one]
  unfold pairField
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,hh,Matrix.mul_one]
  rfl

theorem mean_block_max (hm : HasMean A B (1/2) M) (hx : X.IsHermitian)
    (hp : (fromBlocks A X X B).PosSemidef) : (M-X).PosSemidef := by
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := hm
  have hp' := mean_block_congr hp V⁻¹
  rw [mean_block_diag_undo hv a,mean_block_diag_undo hv b] at hp'
  have hy : (V⁻¹ * X * (V⁻¹)ᴴ).IsHermitian := by
    change (V⁻¹ * X * (V⁻¹)ᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hx.eq,Matrix.mul_assoc]
  have hh := (mean_block_diagonal ha hb hy hp').mul_mul_conjTranspose_same V
  have he := Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hv)
  have he' : (V⁻¹)ᴴ * Vᴴ = 1 := by rw [← conjTranspose_mul,he,conjTranspose_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc V (V⁻¹*X),
    ← Matrix.mul_assoc V V⁻¹,he,Matrix.one_mul,Matrix.mul_assoc X,he',Matrix.mul_one] at hh
  exact hh

end QuantumCommon
