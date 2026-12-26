import QuantumSpectral.RegCongDiag

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


theorem reg_prod {A : Space d} (pa : A.PosDef) (u : ℝ) :
    matPosRpow A u * matPosRpow A (-u) = 1 := by
  rw [matPosRpow_mul_matPosRpow pa.isHermitian,add_neg_cancel]
  apply pa.isUnit.mul_right_cancel
  rw [Matrix.one_mul]
  exact supportProj_mul_self_psd (moment_isPSD pa.posSemidef)

theorem reg_power_gram {B K E : Space d} (pk : K.PosSemidef)
    (pd : D = B*Bᴴ) (pe : E = B*K*Bᴴ) (e : D+E=1) (h : ℝ) :
    B * matPosRpow K h * Bᴴ = matPosRpow D (1-h) * matPosRpow E h := by
  have pm : D.PosSemidef := pd.symm ▸ posSemidef_self_mul_conjTranspose B
  have g : E = 1-D := eq_sub_of_add_eq' e
  have p : matPosRpow D 0 * B = B := meet_fixed pm pd.ge
  have k : (matPosRpow D (-1) - 1) * B = B * K := by
    have v : B*(K+1)*Bᴴ = 1 := by
      rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,← pe,← pd,add_comm,e]
    have eq : D * (B * (K+1)) = B := by
      have hv : Bᴴ * (B*(K+1)) = 1 := mul_eq_one_comm.mp v
      rw [pd,Matrix.mul_assoc,hv,Matrix.mul_one]
    have l := congrArg (fun Z => matPosRpow D (-1) * Z) eq
    have o : matPosRpow D (-1) * D = matPosRpow D 0 := by
      conv_lhs => rhs; rw [← matPosRpow_one_eq_self (moment_isPSD pm)]
      rw [matPosRpow_mul_matPosRpow pm.isHermitian,neg_add_cancel]
    rw [← Matrix.mul_assoc,o,← Matrix.mul_assoc,p,Matrix.mul_add,Matrix.mul_one] at l
    rw [Matrix.sub_mul,Matrix.one_mul,← l,add_sub_cancel_right]
  have a := meet_pair_intertwine
    ((isPSD_matPosRpow pm.isHermitian (-1)).1.sub Matrix.isHermitian_one) pk.isHermitian k h
  rw [← a,Matrix.mul_assoc,← pd,g,reg_diag pm]

end QuantumSpectral
#print axioms QuantumSpectral.reg_prod
#print axioms QuantumSpectral.reg_power_gram

