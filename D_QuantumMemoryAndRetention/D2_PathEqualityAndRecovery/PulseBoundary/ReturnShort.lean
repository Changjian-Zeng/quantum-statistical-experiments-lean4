import ReturnOrder
import ReturnChannel

noncomputable section
namespace LieMemory
open QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {F E : Type} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]
    {b : ℕ} {J : Matrix (Fin b) (Fin r) ℂ} {D : Matrix (Fin b) (Fin b) ℂ}

theorem loss_channel_mono {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    (Φ : CPTPMap ι ο) {M N : Matrix ι ι ℂ} (h : M ≤ N) : Φ.apply M ≤ Φ.apply N :=
  (loewnerLE_iff_le _ _).mp (Φ.apply_loewnerLE ((loewnerLE_iff_le _ _).mpr h))

def cutAux (J : Matrix (Fin b) (Fin r) ℂ) (D : Matrix (Fin b) (Fin b) ℂ) :=
  (Jᴴ * (D⁻¹ * J))⁻¹

theorem steady_solve (hD : D.PosDef) (J : Matrix (Fin b) (Fin r) ℂ) :
    D * (D⁻¹ * J) = J := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit),
    Matrix.one_mul]

theorem steady_cut_pd (hJ : Jᴴ * J = 1) (hD : D.PosDef) : (cutAux J D).PosDef :=
  (layer_solution_pd hD.posSemidef (steady_solve hD J) (loss_isometry_inj hJ)).inv

theorem steady_tensor_iso (F : Type) [Fintype F] [DecidableEq F] (hJ : Jᴴ * J = 1) :
    ((1 : Matrix F F ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix F F ℂ) ⊗ₖ J) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,hJ,
    one_kronecker_one]

theorem steady_tensor_iff {P : Matrix F F ℂ}
    (hJ : Jᴴ * J = 1) (hD : D.PosDef) (hp : P.PosDef)
    (T : Matrix (F × Fin r) (F × Fin r) ℂ) :
    ((1 : Matrix F F ℂ) ⊗ₖ J) * T * ((1 : Matrix F F ℂ) ⊗ₖ J)ᴴ ≤ P ⊗ₖ D ↔
    T ≤ P ⊗ₖ cutAux J D := by
  have hh : (P ⊗ₖ D) * (P⁻¹ ⊗ₖ (D⁻¹ * J)) = (1 : Matrix F F ℂ) ⊗ₖ J := by
    rw [← mul_kronecker_mul,steady_solve hD,Matrix.mul_nonsing_inv _ 
      ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)]
  rw [shorted_order_iff (hp.kronecker hD).posSemidef hh
    (loss_isometry_inj (steady_tensor_iso F hJ))]
  apply iff_of_eq
  apply congrArg (fun W => T ≤ W)
  rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul]
  have h := layer_solution_pd hD.posSemidef (steady_solve hD J) (loss_isometry_inj hJ)
  apply Matrix.inv_eq_right_inv
  unfold cutAux
  rw [← mul_kronecker_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
    one_kronecker_one]

theorem steady_cut_channel (Φ : CPTPMap (F × Fin b) (E × Fin b))
    (hJ : Jᴴ * J = 1)
    (he : ∀ j, ((1 : Matrix E E ℂ) ⊗ₖ J) * (((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ *
      Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J)) = Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J))
    {P : Matrix F F ℂ} {Q : Matrix E E ℂ}
    (hp : P.PosDef) (hq : Q.PosDef) (hd : D.PosDef) (h : Φ.apply (P ⊗ₖ D) ≤ Q ⊗ₖ D) :
    (carry_channel Φ _ _ (steady_tensor_iso F hJ) (steady_tensor_iso E hJ) he).apply
      (P ⊗ₖ cutAux J D) ≤ Q ⊗ₖ cutAux J D := by
  apply (steady_tensor_iff hJ hd hq _).mp
  rw [carry_channel_apply]
  exact (loss_channel_mono Φ ((steady_tensor_iff hJ hd hp _).mpr le_rfl)).trans h

end LieMemory
