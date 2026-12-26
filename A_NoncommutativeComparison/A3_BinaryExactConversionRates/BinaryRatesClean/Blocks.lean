import Renyi
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Matrix Unitary
open scoped ComplexOrder
namespace QCert

variable {I J : Type} {A B : Sq I} {U V : Sq J}

def blk (A : Sq I) (U : Sq J) : Sq (I ⊕ J) := fromBlocks A 0 0 U

theorem blk_sub (A : Sq I) (U : Sq J) (B : Sq I) (V : Sq J) :
    blk A U - blk B V = blk (A-B) (U-V) := by
  ext i j
  cases i <;> cases j <;> simp [blk]

theorem blk_star (A : Sq I) (U : Sq J) : (blk A U)ᴴ = blk Aᴴ Uᴴ := by
  simp only [blk,fromBlocks_conjTranspose,conjTranspose_zero]

variable [Fintype I] [Fintype J]

theorem blk_trace (A : Sq I) (U : Sq J) : (blk A U).trace = A.trace + U.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type, blk]

theorem blk_mul (A : Sq I) (U : Sq J) (B : Sq I) (V : Sq J) :
    blk A U * blk B V = blk (A*B) (U*V) := by
  simp [blk,fromBlocks_multiply]

theorem blk_posSemidef (hr : A.PosSemidef) (hU : U.PosSemidef) :
    (blk A U).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (blk A U)ᴴ = _
    rw [blk_star, hr.1.eq, hU.1.eq]
  · intro x
    have h := add_nonneg (hr.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hU.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
    simpa [blk,fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def] using h

theorem blk_posDef (hr : A.PosDef) (hU : U.PosDef) : (blk A U).PosDef := by
  classical
  apply (blk_posSemidef hr.posSemidef hU.posSemidef).posDef_iff_isUnit.mpr
  have ha := A.isUnit_iff_isUnit_det.mp hr.isUnit
  have hu := U.isUnit_iff_isUnit_det.mp hU.isUnit
  refine ⟨⟨blk A U,blk A⁻¹ U⁻¹,?_,?_⟩,rfl⟩
  · rw [blk_mul, Matrix.mul_nonsing_inv A ha, Matrix.mul_nonsing_inv U hu]
    exact fromBlocks_one
  · rw [blk_mul, Matrix.nonsing_inv_mul A ha, Matrix.nonsing_inv_mul U hu]
    exact fromBlocks_one

variable [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem blk_realDiag (d : I → ℝ) (e : J → ℝ) :
    blk (realDiag d) (realDiag e) = realDiag (Sum.elim d e) := by
  unfold blk realDiag
  rw [fromBlocks_diagonal]
  apply congrArg diagonal
  funext i
  cases i <;> rfl

theorem mpow_blk (hr : A.PosDef) (hU : U.PosDef) (p : ℝ) :
    mpow (blk A U) p = blk (mpow A p) (mpow U p) := by
  let W : Sq I := hr.1.eigenvectorUnitary
  let Z : Sq J := hU.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self hr.1.eigenvectorUnitary
  have hw' : W * Wᴴ = 1 := coe_mul_star_self hr.1.eigenvectorUnitary
  have hz : Zᴴ * Z = 1 := coe_star_mul_self hU.1.eigenvectorUnitary
  have hz' : Z * Zᴴ = 1 := coe_mul_star_self hU.1.eigenvectorUnitary
  have h₁ : (blk W Z)ᴴ * (blk W Z) = 1 := by
    rw [blk_star,blk_mul,hw,hz]
    exact fromBlocks_one
  have h₂ : (blk W Z) * (blk W Z)ᴴ = 1 := by
    rw [blk_star,blk_mul,hw',hz']
    exact fromBlocks_one
  let d := hr.1.eigenvalues
  let e := hU.1.eigenvalues
  have hd : blk A U = blk W Z * realDiag (Sum.elim d e) * (blk W Z)ᴴ := by
    rw [← blk_realDiag,blk_star,blk_mul,blk_mul]
    exact congrArg₂ blk (spec_eq hr.1) (spec_eq hU.1)
  have hf : (fun i => (Sum.elim d e i)^p) =
      Sum.elim (fun i => d i ^ p) (fun j => e j ^ p) := by
    funext i
    cases i <;> rfl
  rw [mpow_of_diag (blk_posDef hr hU).1 p _ h₁ h₂ hd, hf, ← blk_realDiag, blk_star,
    blk_mul,blk_mul,mpow_eq hr.1,mpow_eq hU.1]

theorem sandTrace_blk (hr : A.PosDef) (hs : B.PosDef) (hU : U.PosDef)
    (hV : V.PosDef) (t : ℝ) :
    sandTrace (blk A U) (blk B V) t = sandTrace A B t + sandTrace U V t := by
  have he : sandMat (blk A U) (blk B V) t = blk (sandMat A B t) (sandMat U V t) := by
    unfold sandMat
    rw [mpow_blk hs hV,blk_mul,blk_mul]
  unfold sandTrace
  rw [he,mpow_blk (sandMat_posDef hr hs t)
    (sandMat_posDef hU hV t), blk_trace]

omit [DecidableEq I] [Fintype I] in
theorem scale_posDef (hr : A.PosDef) {w : ℝ} (hw : 0 < w) :
    ((w:ℂ) • A).PosDef := by
  have h : w • A = (w:ℂ) • A := RCLike.real_smul_eq_coe_smul (K := ℂ) w A
  rw [← h]
  exact hr.smul hw

theorem diag_scale (W : Sq I) (d : I → ℝ) (w : ℝ) :
    W * realDiag (fun i => w*d i) * Wᴴ =
      (w:ℂ) • (W * realDiag d * Wᴴ) := by
  have hd : realDiag (fun i => w*d i) = (w:ℂ) • realDiag d := by
    unfold realDiag
    rw [← diagonal_smul]
    apply congrArg diagonal
    funext i
    exact Complex.ofReal_mul w (d i)
  rw [hd, Matrix.mul_smul, Matrix.smul_mul]

theorem mpow_scale (hr : A.PosDef) {w : ℝ} (hw : 0 < w) (p : ℝ) :
    mpow ((w:ℂ) • A) p = ((w^p : ℝ):ℂ) • mpow A p := by
  let W : Sq I := hr.1.eigenvectorUnitary
  let d := hr.1.eigenvalues
  have hw₁ : Wᴴ * W = 1 := coe_star_mul_self hr.1.eigenvectorUnitary
  have hw₂ : W * Wᴴ = 1 := coe_mul_star_self hr.1.eigenvectorUnitary
  have hd : (w:ℂ) • A = W * realDiag (fun i => w*d i) * Wᴴ := by
    rw [diag_scale]
    exact congrArg (fun M : Sq I => (w:ℂ) • M) (spec_eq hr.1)
  have he (i : I) : (w*d i)^p = w^p * (d i)^p :=
    Real.mul_rpow hw.le (hr.eigenvalues_pos i).le
  rw [mpow_of_diag (scale_posDef hr hw).1 p _ hw₁ hw₂ hd, funext he,
    diag_scale W (fun i => d i ^ p), mpow_eq hr.1]

theorem sand_power {t : ℝ} (ht : 0 < t) :
    ((1-t)/(2*t) + 1 + (1-t)/(2*t))*t = 1 := by
  field_simp
  ring

theorem sandTrace_scale (hr : A.PosDef) (hs : B.PosDef) {w t : ℝ}
    (hw : 0 < w) (ht : 0 < t) :
    sandTrace ((w:ℂ) • A) ((w:ℂ) • B) t = w • sandTrace A B t := by
  let p := (1-t)/(2*t)
  have he : sandMat ((w:ℂ) • A) ((w:ℂ) • B) t =
      ((w^(p+1+p) : ℝ):ℂ) • sandMat A B t := by
    rw [Real.rpow_add hw (p+1) p, Real.rpow_add hw p 1, Real.rpow_one]
    simp only [sandMat, mpow_scale hs hw, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_mul, mul_assoc, p]
  unfold sandTrace
  rw [he, mpow_scale (sandMat_posDef hr hs t) (Real.rpow_pos_of_pos hw _) t,
    ← Real.rpow_mul hw.le, show (p+1+p)*t = 1 from sand_power ht, Real.rpow_one, trace_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) w _).symm

end QCert
#print axioms QCert.blk
#print axioms QCert.blk_sub
#print axioms QCert.blk_star
#print axioms QCert.blk_trace
#print axioms QCert.blk_mul
#print axioms QCert.blk_posSemidef
#print axioms QCert.blk_posDef
#print axioms QCert.blk_realDiag
#print axioms QCert.mpow_blk
#print axioms QCert.sandTrace_blk
#print axioms QCert.scale_posDef
#print axioms QCert.diag_scale
#print axioms QCert.mpow_scale
#print axioms QCert.sand_power
#print axioms QCert.sandTrace_scale
