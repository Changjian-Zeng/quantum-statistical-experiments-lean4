import ReadingConclusion

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

theorem stack_two {D E F : Type} [Fintype D] [Fintype E] [Fintype F]
    {X : Sq D} {A : Sq E} {B : Sq F} {U : Matrix E D ℂ} {V : Matrix F D ℂ} {t : ℝ}
    (hx : X.PosSemidef) (ht : 0 < t) (hu : U*X*Uᴴ ≤ A) (hv : V*X*Vᴴ ≤ t • B) :
    fromRows U V * X * (fromRows U V)ᴴ ≤ (1+t) • (fromBlocks A 0 0 B) := by
  let a := Real.sqrt t
  let b := -a⁻¹
  let Q := fromRows (a • U) (b • V)
  have pa : 0 < a := Real.sqrt_pos.mpr ht
  have aa : a*a = t := Real.mul_self_sqrt ht.le
  have ab : a*b = -1 := by rw [show b = -a⁻¹ from rfl,mul_neg,mul_inv_cancel₀ pa.ne']
  have ba : b*a = -1 := (mul_comm _ _).trans ab
  have bb : b*b = t⁻¹ := by rw [show b = -a⁻¹ from rfl,neg_mul_neg,← mul_inv,aa]
  have e : fromRows U V * X * (fromRows U V)ᴴ + Q * X * Qᴴ =
      blk ((1+t) • (U*X*Uᴴ)) ((1+t⁻¹) • (V*X*Vᴴ)) := by
    unfold Q
    rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
      fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]
    simp only [conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,aa,bb,ab,ba,neg_smul,one_smul,fromBlocks_add,
      add_neg_cancel,blk,add_smul]
  have v : (1+t⁻¹) • (V*X*Vᴴ) ≤ (1+t) • B := by
    have g := smul_le_smul_of_nonneg_left hv (show 0 ≤ 1+t⁻¹ by positivity)
    rwa [smul_smul,add_mul,one_mul,inv_mul_cancel₀ ht.ne',add_comm t] at g
  have u := smul_le_smul_of_nonneg_left hu (show 0 ≤ 1+t by positivity)
  have p := blk_posSemidef (Matrix.le_iff.mp u) (Matrix.le_iff.mp v)
  rw [← blk_sub,← e,← Matrix.le_iff] at p
  have eq : blk ((1+t) • A) ((1+t) • B) = (1+t) • fromBlocks A 0 0 B := by
    ext i j : 1
    cases i <;> cases j <;> simp [blk]
  rw [eq] at p
  exact (le_add_of_nonneg_right (hx.mul_mul_conjTranspose_same Q).nonneg).trans p

end CongruentForms
#print axioms CongruentForms.stack_two