import QuantumSpectral.GroupsSupport

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {P Q R X : Space d}

theorem orthogonal_compl_idem (id : P*P=P) : (1-P)*(1-P) = 1-P := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,id,sub_self,sub_zero]

theorem orthogonal_compl_psd (h : Pᴴ=P) (id : P*P=P) : (1-P).PosSemidef := by
  have hp := posSemidef_self_mul_conjTranspose (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,h,orthogonal_compl_idem id] at hp

theorem orthogonal_norm_sq (h : Pᴴ=P) (id : P*P=P) (X : Space d) :
    ‖P*X‖^2 = (Xᴴ * (P * X)).trace.re := by
  rw [← frobenius_square,sq,conjTranspose_mul,h,Matrix.mul_assoc,← Matrix.mul_assoc P,id]

theorem orthogonal_sq_sum (h : Pᴴ=P) (id : P*P=P) (X : Space d) :
    ‖P*X‖^2 + ‖(1-P)*X‖^2 = ‖X‖^2 := by
  rw [orthogonal_norm_sq h id,orthogonal_norm_sq
    (show (1-P)ᴴ = 1-P by rw [conjTranspose_sub,conjTranspose_one,h])
    (orthogonal_compl_idem id),← Complex.add_re,← Matrix.trace_add,← Matrix.mul_add,
    ← Matrix.add_mul,add_sub_cancel,Matrix.one_mul,← frobenius_square,sq]

theorem orthogonal_norm_le (h : Pᴴ=P) (id : P*P=P) (X : Space d) :
    ‖P*X‖ ≤ ‖X‖ := by
  nlinarith [orthogonal_sq_sum h id X, norm_nonneg X, sq_nonneg ‖(1-P)*X‖]

theorem orthogonal_norm_fixed (h : Pᴴ=P) (id : P*P=P) (eq : ‖X‖ ≤ ‖P*X‖) :
    P*X=X := by
  have z : ‖(1-P)*X‖ = 0 := by
    nlinarith [orthogonal_sq_sum h id X, norm_nonneg X]
  rw [norm_eq_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
  exact z.symm

theorem orthogonal_kill (h : Pᴴ=P) (id : P*P=P) (k : Qᴴ=Q) (ie : Q*Q=Q)
    (z : ((1-P)+(1-Q))*X = 0) : P*X=X ∧ Q*X=X := by
  have s : ‖(1-P)*X‖^2 + ‖(1-Q)*X‖^2 = 0 := by
    rw [orthogonal_norm_sq (show (1-P)ᴴ = 1-P by rw [conjTranspose_sub,conjTranspose_one,h])
      (orthogonal_compl_idem id),orthogonal_norm_sq
      (show (1-Q)ᴴ = 1-Q by rw [conjTranspose_sub,conjTranspose_one,k])
      (orthogonal_compl_idem ie),← Complex.add_re,← Matrix.trace_add,← Matrix.mul_add,
      ← Matrix.add_mul,z,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]
  have a : ‖(1-P)*X‖ = 0 := by nlinarith [sq_nonneg ‖(1-Q)*X‖]
  have b : ‖(1-Q)*X‖ = 0 := by nlinarith [sq_nonneg ‖(1-P)*X‖]
  rw [norm_eq_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at a b
  exact ⟨a.symm,b.symm⟩

end QuantumSpectral

#print axioms QuantumSpectral.orthogonal_compl_idem
#print axioms QuantumSpectral.orthogonal_compl_psd
#print axioms QuantumSpectral.orthogonal_norm_sq
#print axioms QuantumSpectral.orthogonal_sq_sum
#print axioms QuantumSpectral.orthogonal_norm_le
#print axioms QuantumSpectral.orthogonal_norm_fixed
#print axioms QuantumSpectral.orthogonal_kill
