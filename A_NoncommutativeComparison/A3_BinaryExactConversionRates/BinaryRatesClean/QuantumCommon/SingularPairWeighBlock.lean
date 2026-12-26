import QuantumCommon.SingularPairWeigh

/-! Match a weighted block to the scaled common mass. The two block
lengths need not coincide. All powers, including zero, use their
original word types on the operational side. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] {A B : Sq I}

theorem common_trace_reindex {J : Type} [Fintype J] (e : J ≃ I) (A B : Sq I) :
    commonTraces (A.submatrix e e) (B.submatrix e e) = commonTraces A B := by
  apply Set.Subset.antisymm
  · apply trace_set_mono
    refine ⟨positiveReindex e.symm,?_⟩
    have undo (M : Sq I) : (positiveReindex e.symm).act (M.submatrix e e) = M := by
      change (M.submatrix e e).submatrix e.symm e.symm = M
      ext i j
      simp
    intro i
    fin_cases i
    · exact undo A
    · exact undo B
  · exact trace_set_mono ⟨positiveReindex e,fun i => by fin_cases i <;> rfl⟩

variable [DecidableEq I] {x y t : ℝ} {n m : ℕ}

theorem weighted_block_iff (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hx : 0 < x) (hy : 0 < y) (he : (n:ℝ)*log (x/y) = m*t) :
    (∃ W : Sq (Fin m → I), IsQuantumState W ∧
      (tensorPowerMat A m - ((x^n:ℝ):ℂ) • W).PosSemidef ∧
      (tensorPowerMat B m - ((y^n:ℝ):ℂ) • W).PosSemidef) ↔
    x^n ≤ maximalMass A (tiltRow B t) m := by
  have ps {Z : Sq I} (hz : IsQuantumState Z) : (tensorPowerMat Z m).PosSemidef := by
    rw [← tpow_word]
    exact (tpow_psd hz.1 m).submatrix _
  have hs : exp (m*t) = x^n / y^n := by
    rw [← he,Real.exp_nat_mul,Real.exp_log (div_pos hx hy),div_pow]
  have eq := common_trace_reindex (recursiveWord I m) (tpow A m) (tpow (tiltRow B t) m)
  rw [tpow_word,tpow_word] at eq
  have es : tensorPowerMat (tiltRow B t) m = (((x^n / y^n:ℝ):ℂ) • tensorPowerMat B m) := by
    rw [← tpow_word,← tpow_word,tiltRow_tpow,tiltRow,hs]
    rfl
  rw [es] at eq
  rw [weighted_mass_psd_iff (ps ha) (ps hb) (pow_pos hx n) (pow_pos hy n),eq]
  rfl

end QuantumCommon
