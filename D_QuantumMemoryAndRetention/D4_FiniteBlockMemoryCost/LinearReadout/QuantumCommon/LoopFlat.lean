import QuantumCommon.LoopBell

/-! The symmetric seed on the diagonal is fixed by both joint edge
operators. Its lifted vectors have the same off-diagonal transport. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker

private theorem loop_flat_fixed (i j : Fin 4) :
    (loopU i j ⊗ₖ loopU i j) *ᵥ loopBellSeed (0,0) = loopBellSeed (0,0) := by
  obtain ⟨c,hc⟩ := loop_bell_eigen (0,0) i j
  have h : ((loopU i j ⊗ₖ loopU i j) *ᵥ loopBellSeed (0,0)) (0,0) = 1 := by
    unfold loopU
    split_ifs <;> norm_num [loopFlip,loopSign,loopBellSeed,mulVec,dotProduct,
      kroneckerMap_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
  rw [hc,Pi.smul_apply,smul_eq_mul,show loopBellSeed (0,0) (0,0) = 1 by
    simp [loopBellSeed],mul_one] at h
  rw [hc,h,one_smul]

theorem loop_flat_gram (i j : Fin 4) :
    ((loopV i ⊗ₖ loopV i)ᴴ * (loopV j ⊗ₖ loopV j)) *ᵥ loopBellSeed (0,0) =
      (if i = j then (9:ℂ) else 1) • loopBellSeed (0,0) := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,loop_gram]
  split
  · let I := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have he : ((3:ℂ) • I) ⊗ₖ ((3:ℂ) • I) = (9:ℂ) • (I ⊗ₖ I) := by
      ext x y
      simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    unfold I at he
    rw [he,one_kronecker_one,smul_mulVec,one_mulVec]
  · rw [loop_flat_fixed,one_smul]

theorem loop_flat_nonzero : loopBell (0,0) 0 ≠ 0 := by
  intro hz
  have h := loop_flat_gram 0 0
  rw [← mulVec_mulVec,show (loopV 0 ⊗ₖ loopV 0) *ᵥ loopBellSeed (0,0) = 0 from hz,
    mulVec_zero] at h
  have hh := congrFun h (0,0)
  norm_num [loopBellSeed] at hh

theorem loop_flat_apply (i j : Fin 4) :
    ((36:ℂ) • (loopX i ⊗ₖ loopX i)) *ᵥ loopBell (0,0) j =
      (if i = j then (9:ℂ) else 1) • loopBell (0,0) i := by
  let W := fun t => loopV t ⊗ₖ loopV t
  have he : (36:ℂ) • (loopX i ⊗ₖ loopX i) = W i * (W i)ᴴ := by
    unfold W loopX
    rw [conjTranspose_kronecker,← mul_kronecker_mul]
    ext x y
    simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  unfold W loopBell
  rw [← mulVec_mulVec,mulVec_mulVec _ (loopV i ⊗ₖ loopV i)ᴴ,loop_flat_gram,mulVec_smul]

end QuantumCommon
