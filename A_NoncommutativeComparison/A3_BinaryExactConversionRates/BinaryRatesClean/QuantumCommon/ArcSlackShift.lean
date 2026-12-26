import QuantumCommon.ArcRootWordGraph

/-! Tensor products and tensor powers of the shifted word traces.
Only the reference row needs to be faithful. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 900000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem arcSlackShift_tensor (u : τ) (hx : (X u).PosDef) (hy : (Y u).PosDef)
    (l : List (τ × ℤ)) :
    arcRootShifted (fun i => X i ⊗ₖ Y i) u l =
      arcRootShifted X u l * arcRootShifted Y u l := by
  have e : indexWord (arcRootLetter (fun i => X i ⊗ₖ Y i) u) l =
      indexWord (arcRootLetter X u) l ⊗ₖ indexWord (arcRootLetter Y u) l := by
    induction l with
    | nil => exact one_kronecker_one.symm
    | cons i l ih =>
      have h : arcRootLetter (fun j => X j ⊗ₖ Y j) u i =
          arcRootLetter X u i ⊗ₖ arcRootLetter Y u i := by
        simp only [arcRootLetter,arcRootShift,indexRelative,mpow_tensor hx hy,
          ← mul_kronecker_mul]
      simp only [indexWord,List.map_cons,List.prod_cons,h] at ih ⊢
      rw [ih,mul_kronecker_mul]
  rw [arcRootShifted,e,← mul_kronecker_mul,trace_kronecker]
  rfl

theorem arcSlackShift_power (u : τ) (hx : (X u).PosDef) (n : ℕ) (l : List (τ × ℤ)) :
    arcRootShifted (fun i => tensorPowerMat (X i) n) u l = arcRootShifted X u l ^ n := by
  have e : indexWord (arcRootLetter (fun i => tensorPowerMat (X i) n) u) l =
      tensorPowerMat (indexWord (arcRootLetter X u) l) n := by
    induction l with
    | nil =>
      change 1 = tensorPowerMat (1 : Sq I) n
      rw [tensorPowerMat_one]
    | cons i l ih =>
      have h : arcRootLetter (fun j => tensorPowerMat (X j) n) u i =
          tensorPowerMat (arcRootLetter X u i) n := by
        simp only [arcRootLetter,arcRootShift,indexRelative,index_mpow_tensorPower hx,
          tensorPowerMat_mul]
      simp only [indexWord,List.map_cons,List.prod_cons,h] at ih ⊢
      rw [ih,tensorPowerMat_mul]
  rw [arcRootShifted,arcRootShifted,e,tensorPowerMat_mul,tensorPowerMat_trace]

end QuantumCommon
