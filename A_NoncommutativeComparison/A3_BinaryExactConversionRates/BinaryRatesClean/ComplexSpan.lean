import SpectralSpan

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

theorem link_span {H : Sq X.D} (hl : Links X X H) (P : Sq X.D → Prop) (zero : P 0)
    (add : ∀ A B, P A → P B → P (A+B)) (smul : ∀ (z:ℂ) A, P A → P (z • A))
    (proj : ∀ A, A.IsHermitian → A*A=A → Links X X A → P A) : P H := by
  have a : P (H + Hᴴ) := by
    apply hermitian_span _ _ P zero add smul proj
    · rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    · intro i
      rw [Matrix.add_mul,Matrix.mul_add,hl i,hl.star i]
  have b : P (Complex.I • (H - Hᴴ)) := by
    apply hermitian_span _ _ P zero add smul proj
    · rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
        Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    · intro i
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,hl i,hl.star i]
  have e : ((2:ℂ)⁻¹) • ((H + Hᴴ) + (-Complex.I) • (Complex.I • (H - Hᴴ))) = H := by
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    module
  exact e ▸ smul _ _ (add _ _ a (smul _ _ b))

end TraceStates
#print axioms TraceStates.link_span
