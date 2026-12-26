import QuantumCommon.SpinPhase

/-! Simultaneous reduction of two complex bases to a real change of basis. -/
namespace QuantumCommon
open Matrix

private theorem spin_unit_product {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha, Matrix.one_mul, hb]

theorem spin_first_projector {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : ∀ i, A i 0 = B i 0) (p : ℝ) :
    A * spinDiag p 1 * Aᴴ = B * spinDiag p 1 * Bᴴ := by
  ext i j
  have e := congrArg (fun M => M i j) ((mul_eq_one_comm.mp ha).trans (mul_eq_one_comm.mp hb).symm)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h] at e
  have e' := add_left_cancel e
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [spinDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, h]
  linear_combination ((((1-p) ^ (1-(1 : Fin 2).val) * p ^ (1 : Fin 2).val : ℝ) : ℂ)) * e'

theorem spin_align (U V : Matrix (Fin 2) (Fin 2) ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (c s : ℝ), Wᴴ * W = 1 ∧
      0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      (∀ p : ℝ, U * spinDiag p 1 * Uᴴ = W * spinDiag p 1 * Wᴴ) ∧
      (∀ p : ℝ, V * spinDiag p 1 * Vᴴ =
        W * (spinBits c s * spinDiag p 1 * (spinBits c s)ᴴ) * Wᴴ) := by
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have hu'' : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, hu']
  obtain ⟨D,c,s,hd,hc,hs,he,hcomm,hcol⟩ := spin_phase (Uᴴ * V) (spin_unit_product hu'' hv)
  have hw := spin_unit_product hu hd
  refine ⟨U * D,c,s,hw,hc,hs,he,?_,?_⟩
  · intro p
    rw [conjTranspose_mul, Matrix.mul_assoc U D, hcomm, ← Matrix.mul_assoc U,
      Matrix.mul_assoc (U * spinDiag p 1), ← Matrix.mul_assoc D, mul_eq_one_comm.mp hd,
      Matrix.one_mul]
  · intro p
    have hx : ∀ i, V i 0 = (U * D * spinBits c s) i 0 := by
      intro i
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hcol]
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hu', Matrix.one_mul]
    rw [spin_first_projector hv (spin_unit_product hw (spin_bits_unit he)) hx,
      conjTranspose_mul (U * D) (spinBits c s)]
    simp only [Matrix.mul_assoc]

end QuantumCommon

