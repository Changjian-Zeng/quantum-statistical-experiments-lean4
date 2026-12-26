import QuantumCommon.LossFrame

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {α : Type} [Fintype α] [DecidableEq α]
variable {β : Type} [Fintype β] [DecidableEq β]

variable {X S : Fin 2 → Matrix ι ι ℂ} {U F : Fin 2 → Matrix ι τ ℂ}
    {A : Matrix ι ι ℂ}

variable {D R : Fin 2 → Matrix α α ℂ} {Z H : Fin 2 → Matrix α β ℂ}
    {C : Matrix α α ℂ} {J : Matrix ι τ ℂ}

theorem loss_tower (hs : layerSupport X S)
    (hj : Jᴴ * J = 1) (hf : ∀ i, X i * F i = J)
    (ha : capturesTop (S 0 * S 1 * S 0) (J * Jᴴ))
    (hd : lossFrame D R Z H c C) (n : ℕ) :
    lossFrame (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (S i) n ⊗ₖ R i)
      (fun i => layerPower J n ⊗ₖ Z i)
      (fun i => layerPower (F i) n ⊗ₖ H i) c
      (tensorPowerMat (S 0 * S 1 * S 0) n ⊗ₖ C) := by
  have hp (i) : S i * J = J := by rw [← hf i, ← Matrix.mul_assoc,(hs i).2.1]
  obtain ⟨hr,hh,hu,ht,hc,hg,hb,he⟩ := hd
  refine ⟨support_power hs hr n,?_,?_,?_,hc,?_,?_,?_⟩
  · intro i
    rw [← mul_kronecker_mul,layerPower_mul,hf,hh]
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,layerPower_gram,hj,hu,
      tensorPowerMat_one,one_kronecker_one]
  · rw [← mul_kronecker_mul,layerPower_mul,hp,ht]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,tensorPowerMat_mul,tensorPowerMat_mul,hg]
    ext x y
    simp only [Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    ring
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,layerPower_range]
    exact top_tower ha hb n
  · rw [← mul_kronecker_mul,layerPower_mul,he,Matrix.mul_assoc,hp,Matrix.mul_assoc,hp,hp]

omit [DecidableEq ι] in
theorem loss_isometry_inj (hj : Jᴴ * J = 1) : ∀ x, J *ᵥ x = 0 → x = 0 := by
  intro x hx
  have hh : Jᴴ *ᵥ (J *ᵥ x) = 0 := by rw [hx,mulVec_zero]
  rwa [mulVec_mulVec,hj,one_mulVec] at hh

omit [DecidableEq ι] in
theorem loss_inverse_tensor (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef)
    (hj : Jᴴ * J = 1) (hf : ∀ i, X i * F i = J)
    (hz : lossFrame D R Z H c C) (n : ℕ) (i : Fin 2) :
    ((layerPower J n ⊗ₖ Z i)ᴴ * (layerPower (F i) n ⊗ₖ H i))⁻¹ =
      tensorPowerMat (Jᴴ * F i)⁻¹ n ⊗ₖ ((Z i)ᴴ * H i)⁻¹ := by
  have h1 := layer_solution_pd (hx i) (hf i) (loss_isometry_inj hj)
  have h2 := layer_solution_pd (hd i) (hz.2.1 i) (loss_frame_inj hz i)
  rw [conjTranspose_kronecker,← mul_kronecker_mul,layerPower_gram]
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul,tensorPowerMat_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h2.isUnit),
    tensorPowerMat_one,one_kronecker_one]

end QuantumCommon
