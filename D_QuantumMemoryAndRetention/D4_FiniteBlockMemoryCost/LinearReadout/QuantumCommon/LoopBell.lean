import QuantumCommon.LoopBellCore
import QuantumCommon.LoopGram

/-! The lifted Bell vectors split every joint row into four lines.
Vectors with different Bell labels remain orthogonal across all rows. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

def loopBell (b : Fin 2 × Fin 2) (i : Fin 4) : Fin 12 × Fin 12 → ℂ :=
  (loopV i ⊗ₖ loopV i) *ᵥ loopBellSeed b

private theorem loop_bell_gram (b : Fin 2 × Fin 2) (i j : Fin 4) :
    ∃ c : ℂ, ((loopV i ⊗ₖ loopV i)ᴴ * (loopV j ⊗ₖ loopV j)) *ᵥ loopBellSeed b =
      c • loopBellSeed b := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,loop_gram]
  split
  · let I := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hu : ((3:ℂ) • I) ⊗ₖ ((3:ℂ) • I) = (9:ℂ) • (I ⊗ₖ I) := by
      ext x y
      simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    unfold I at hu
    exact ⟨9,by rw [hu,one_kronecker_one,smul_mulVec,one_mulVec]⟩
  · exact loop_bell_eigen b i j

theorem loop_bell_orthogonal (b c : Fin 2 × Fin 2) (h : b ≠ c) (i j : Fin 4) :
    star (loopBell b i) ⬝ᵥ loopBell c j = 0 := by
  obtain ⟨z,hz⟩ := loop_bell_gram c i j
  unfold loopBell
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,mulVec_mulVec,hz,dotProduct_smul,
    loop_bell_seed_orthogonal b c h,smul_zero]

private theorem loop_bell_push {ι : Type} (W : Matrix ι (Fin 2 × Fin 2) ℂ) :
    (∑ b, vecProj (W *ᵥ loopBellSeed b)) = (2:ℂ) • (W * Wᴴ) := by
  have h (x : Fin 2 × Fin 2 → ℂ) : vecProj (W *ᵥ x) = W * vecProj x * Wᴴ := by
    rw [vecProj,vecProj,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum,loop_bell_seed_resolution,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

theorem loop_bell_sum (i : Fin 4) :
    loopX i ⊗ₖ loopX i = (72:ℂ)⁻¹ • (∑ b, vecProj (loopBell b i)) := by
  unfold loopBell loopX
  rw [loop_bell_push,conjTranspose_kronecker,← mul_kronecker_mul]
  ext x y
  simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end QuantumCommon
