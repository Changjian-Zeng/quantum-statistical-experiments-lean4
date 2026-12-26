import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I O F U : Type} [Fintype I] [Fintype O] [Fintype F] [Fintype U]
    {V : Matrix I O ℂ} {C : Matrix I F ℂ} {D' : Matrix O U ℂ}

theorem corner_right [DecidableEq U] (hd : D'ᴴ * D' = 1)
    (he : C * Cᴴ * V = V * (D' * D'ᴴ)) : C * (Cᴴ * V * D') = V * D' := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_assoc, hd,
    Matrix.mul_one]

theorem corner_left [DecidableEq F] (hc : Cᴴ * C = 1)
    (he : C * Cᴴ * V = V * (D' * D'ᴴ)) : Cᴴ * V * D' * D'ᴴ = Cᴴ * V := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc,
    Matrix.one_mul]

theorem column_normalize [DecidableEq O] [DecidableEq U] {E : Type} [Fintype E]
    {R : E → Matrix I O ℂ} (hn : ∑ e, (R e)ᴴ * R e = 1) (hd : D'ᴴ * D' = 1)
    (he : ∀ e, C * Cᴴ * R e = R e * (D' * D'ᴴ)) :
    ∑ e, (Cᴴ * R e * D')ᴴ * (Cᴴ * R e * D') = 1 := by
  trans D'ᴴ * (∑ e, (R e)ᴴ * R e) * D'
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_assoc _ C, corner_right hd (he e)]
    simp only [Matrix.mul_assoc]
  · rw [hn, Matrix.mul_one, hd]

theorem column_corners [DecidableEq F] [DecidableEq U]
    {D G : Type} [Fintype D] [Fintype G] [DecidableEq D] [DecidableEq G]
    {A : Matrix I D ℂ} {J : Matrix D F ℂ} {B : Matrix O G ℂ} {T : Matrix G U ℂ}
    (ha : Aᴴ * A = 1) (hj : Jᴴ * J = 1) (hb : Bᴴ * B = 1) (ht : Tᴴ * T = 1)
    (g : (A * J) * (A * J)ᴴ * V = V * ((B * T) * (B * T)ᴴ)) :
    (Aᴴ * V * B) * T = J * ((A * J)ᴴ * V * (B * T)) ∧
    ((A * J)ᴴ * V * (B * T)) * Tᴴ = Jᴴ * (Aᴴ * V * B) := by
  have aj : (A * J)ᴴ * (A * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha, Matrix.one_mul, hj]
  have bt : (B * T)ᴴ * (B * T) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hb, Matrix.one_mul, ht]
  constructor
  · have hr := congrArg (fun X => Aᴴ * X) (corner_right bt g)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A J, ha, Matrix.one_mul] at hr
    simpa only [Matrix.mul_assoc] using hr.symm
  · have hl := congrArg (fun X => X * B) (corner_left aj g)
    rw [conjTranspose_mul B, Matrix.mul_assoc, Matrix.mul_assoc Tᴴ, hb, Matrix.mul_one] at hl
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hl

end WordFixed

#print axioms WordFixed.corner_right
#print axioms WordFixed.corner_left
#print axioms WordFixed.column_normalize
#print axioms WordFixed.column_corners
