import QuantumCommon.WinProj

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {U D I : Type} [Fintype U] [Fintype D]

theorem winLift_gram (J : Matrix U I ℂ) {e : D → ℂ} (he : star e ⬝ᵥ e = 1) :
    (winLift J e)ᴴ * winLift J e = Jᴴ * J := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, winLift, of_apply, Fintype.sum_prod_type, star_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ b : D, (star (J a i) * J a j) * (star (e b) * e b) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [dotProduct, Pi.star_apply] at he
      rw [he, mul_one]

omit [Fintype U] [Fintype D] in
theorem winLift_apply [Fintype I] (J : Matrix U I ℂ) (e : D → ℂ) (X : Sq I) :
    winLift J e * X * (winLift J e)ᴴ = (J*X*Jᴴ) ⊗ₖ vecProj e := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [kroneckerMap_apply, Matrix.mul_apply, winLift, Matrix.of_apply,
    conjTranspose_apply, star_mul, vecProj_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [Fintype U] [Fintype D] in
theorem winLift_pure (J : Matrix U Unit ℂ) (e : D → ℂ) :
    winLift J e * (winLift J e)ᴴ = (J*Jᴴ) ⊗ₖ vecProj e := by
  simpa only [Matrix.mul_one] using winLift_apply J e 1
end QuantumCommon
