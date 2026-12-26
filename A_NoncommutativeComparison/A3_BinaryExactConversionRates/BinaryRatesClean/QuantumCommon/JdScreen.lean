import QuantumCommon.JdGramExplicit
import QuantumCommon.JdWeightIter
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000
variable {I O E P : Type} {δ : Fin 2 → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
  [Fintype I] [Fintype O] [Fintype E] [Fintype P] [DecidableEq P]

theorem jdScreen_norm [DecidableEq I] {L : Matrix O I ℂ}
    (hl : (1-Lᴴ*L).PosSemidef) (x : I → ℂ) :
    jdGramSize (L *ᵥ x) ≤ jdGramSize x := by
  have e := (Complex.nonneg_iff.mp (hl.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec,one_mulVec,dotProduct_sub,jdGram_pull,Complex.sub_re,
    jdGram_size_sq,jdGram_size_sq] at e
  nlinarith [jdGram_size_nonneg x]

theorem jdScreen_mul [DecidableEq I] {L : Matrix O I ℂ} {T : Sq I}
    (hl : (1-Lᴴ*L).PosSemidef) (ht : (1-Tᴴ*T).PosSemidef) :
    (1-(L*T)ᴴ*(L*T)).PosSemidef := by
  have he := ht.add (hl.conjTranspose_mul_mul_same T)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,sub_add_sub_cancel] at he
  rw [conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using he

theorem jdScreen_weight [DecidableEq I] {X T : Sq I} {B : Sq O}
    (L : E → Matrix O I ℂ) {c d : ℝ} (hd : 0 ≤ d)
    (h : (∑ e, L e * X * (L e)ᴴ) ≤ c • B) (ht : JdWeight X T d) :
    LoewnerLE (∑ e, (L e*T) * X * (L e*T)ᴴ) (((d*c:ℝ):ℂ) • B) := by
  have he : (((d*c:ℝ):ℂ) • B) = (d*c) • B := by
    ext x y : 1
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [loewnerLE_iff_le,he,mul_smul]
  refine le_trans ?_ (smul_le_smul_of_nonneg_left h hd)
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hp := ((sub_nonneg.mpr ht).posSemidef.mul_mul_conjTranspose_same (L e)).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hp
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using sub_nonneg.mp hp

def jdScreenCols (L : E → Matrix O (Σ i, δ i) ℂ) (T : (i : Fin 2) → Sq (δ i))
    (e : E) : Matrix O (Σ i, δ i) ℂ :=
  Matrix.of fun a x => (columns (L e) x.1 * T x.1) a x.2

omit [∀ i, DecidableEq (δ i)] [Fintype O] [Fintype E] in
theorem jdScreen_stack (L : E → Matrix O (Σ i, δ i) ℂ) (T : (i : Fin 2) → Sq (δ i))
    (i : Fin 2) : columns (winPsiStack (jdScreenCols L T)) i =
      columns (winPsiStack L) i * T i := rfl

end QuantumCommon
