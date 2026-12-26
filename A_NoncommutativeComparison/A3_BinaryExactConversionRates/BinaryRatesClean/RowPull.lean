import BridgeAudit

noncomputable section

namespace WordFixed

open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent
open scoped MatrixOrder ComplexOrder

variable {I O D G : Type} [Fintype I] [Fintype O] [Fintype D] [DecidableEq D]
    [Fintype G] [DecidableEq G] {Z : Sq I} {X : Sq O}
    {A : Matrix I D ℂ} {B : Matrix O G ℂ} {n : ℕ} {V : Matrix (Fin n → I) O ℂ} {m : ℝ}

theorem row_pull (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hz : A * (Aᴴ * Z * A) * Aᴴ = Z)
    (hx : B * (Bᴴ * X * B) * Bᴴ = X) (hm : 0 < m)
    (he : tensorPowerMat Z n * V = (m : ℂ) • (V * X)) :
    (rect A n)ᴴ * V * B * (Bᴴ * X * B) = Real.exp (-(Real.log m)) •
      (tensorPowerMat (Aᴴ * Z * A) n * ((rect A n)ᴴ * V * B)) := by
  have left : Aᴴ * Z = (Aᴴ * Z * A) * Aᴴ := by
    simpa only [← Matrix.mul_assoc, ha, Matrix.one_mul] using
      congrArg (fun T => Aᴴ * T) hz.symm
  have right : B * (Bᴴ * X * B) = X * B := by
    simpa only [Matrix.mul_assoc, hb, Matrix.mul_one] using congrArg (fun T => T * B) hx
  have lift : tensorPowerMat (Aᴴ * Z * A) n * (rect A n)ᴴ =
      (rect A n)ᴴ * tensorPowerMat Z n := by
    rw [rect_star]
    change rect (Aᴴ * Z * A) n * rect Aᴴ n = rect Aᴴ n * rect Z n
    rw [rect_mul, rect_mul]
    exact congrArg (fun T => rect T n) left.symm
  rw [Real.exp_neg, Real.exp_log hm, ← Complex.coe_smul, Complex.ofReal_inv,
    ← Matrix.mul_assoc (tensorPowerMat _ _), ← Matrix.mul_assoc (tensorPowerMat _ _),
    lift, Matrix.mul_assoc _ (tensorPowerMat Z n), he, Matrix.mul_smul, Matrix.smul_mul,
    inv_smul_smul₀ (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')]
  rw [Matrix.mul_assoc _ B, right]
  simp only [Matrix.mul_assoc]

end WordFixed

#print axioms WordFixed.row_pull
