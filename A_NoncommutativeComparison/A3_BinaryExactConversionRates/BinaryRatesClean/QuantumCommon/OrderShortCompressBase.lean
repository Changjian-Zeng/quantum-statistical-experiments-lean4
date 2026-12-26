import QuantumCommon.OrderShort
import QuantumCommon.PositiveOrder

/-! A full affine line inside the positive cone is constant. This
eliminates mixed terms of compressed positive maps without invoking
complete positivity or a factorization of the map. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1400000

private theorem short_scalar_line {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hb
  have e := h (-(a+1)/b)
  rw [div_mul_cancel₀ _ hb] at e
  linarith

variable {I J : Type} [Fintype I] [Fintype J]

theorem short_line_zero {A B : Sq I} (h : ∀ t : ℝ, (A + (t:ℂ) • B).PosSemidef) :
    B = 0 := by
  have ha : A.PosSemidef := by simpa using h 0
  have hab : (A+B).PosSemidef := by simpa using h 1
  have hq (v : I → ℂ) : star v ⬝ᵥ (B *ᵥ v) = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]
      apply short_scalar_line (a := (star v ⬝ᵥ (A *ᵥ v)).re)
      intro t
      have hu := (Complex.nonneg_iff.mp ((h t).dotProduct_mulVec_nonneg v)).1
      rwa [add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
        Complex.add_re,Complex.re_ofReal_mul] at hu
    · have e := (Complex.nonneg_iff.mp (hab.dotProduct_mulVec_nonneg v)).2
      rw [add_mulVec,dotProduct_add,Complex.add_im] at e
      have e' := (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).2
      rw [Complex.zero_im]
      linarith
  have hb : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_,fun v => (hq v).ge⟩
    simpa using hab.1.sub ha.1
  classical
  ext i j
  have hzero := hb.dotProduct_mulVec_zero_iff.mp (hq (Pi.single j 1))
  rw [Matrix.mulVec_single_one] at hzero
  exact congrFun hzero i

theorem short_cross_zero (T : PositiveTP J I) {P : Sq I} {X : Sq J}
    (hp : P.IsHermitian) (hx : X.PosSemidef) (U V : Sq J)
    (hz : P*T.act (V*X*Vᴴ)*P = 0) :
    P*T.act (U*X*Vᴴ + V*X*Uᴴ)*P = 0 := by
  apply short_line_zero (A := P*T.act (U*X*Uᴴ)*P)
  intro t
  let Y := U + (t:ℂ) • V
  have e : Y*X*Yᴴ = U*X*Uᴴ + (t:ℂ) • (U*X*Vᴴ + V*X*Uᴴ) +
      (t:ℂ) • ((t:ℂ) • (V*X*Vᴴ)) := by
    unfold Y
    simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    abel
  have g := (T.positive _ (hx.mul_mul_conjTranspose_same Y)).mul_mul_conjTranspose_same P
  rw [hp.eq,e] at g
  simp only [map_add,map_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    hz,smul_zero,add_zero] at g
  rwa [map_add,Matrix.mul_add,Matrix.add_mul]

end QuantumCommon
