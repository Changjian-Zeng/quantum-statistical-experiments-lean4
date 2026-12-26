import CenterMass

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U]
    {M T : Sq I} {m : U → ℝ} {S : U → Sq I}

theorem mass_complete (hp : M.PosDef) (h : AtSpectrum M m S) : ∑ j, S j = 1 := by
  apply hp.isUnit.mul_right_cancel
  rw [h.support, Matrix.one_mul]

theorem mass_trace_bound (h : AtSpectrum M m S) (j : U) : m j ≤ M.trace.re := by
  have a : AtAngle (S j) (S j) (S j) 1 :=
    ⟨h.herm j, h.idem j, h.herm j, h.idem j, h.herm j, h.idem j, h.ne j, one_pos,
      by simp [h.idem]⟩
  have r := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (h.weight_le j)).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, sub_nonneg, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at r
  exact (le_mul_of_one_le_right (h.pos j).le a.trace_one_le).trans r

omit [DecidableEq I] in
theorem mass_off_diag (h : AtSpectrum M m S) (ht : T * M = M * T)
    {i j : U} (hne : i ≠ j) : S i * T * S j = 0 := by
  have he : (m i : ℂ) • (S i * T * S j) = (m j : ℂ) • (S i * T * S j) := by
    calc
      _ = S i * M * T * S j := by rw [h.eigR, Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by
        rw [Matrix.mul_assoc (S i) M, ← ht, ← Matrix.mul_assoc (S i) T,
          Matrix.mul_assoc, h.eig, Matrix.mul_smul]
  have hn : (m i : ℂ) - (m j : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hne (h.inj (Complex.ofReal_injective e)))
  exact (smul_eq_zero.mp (show ((m i : ℂ) - (m j : ℂ)) • (S i * T * S j) = 0 by
    rw [sub_smul, he, sub_self])).resolve_left hn

theorem mass_commute (hp : M.PosDef) (h : AtSpectrum M m S) (ht : T * M = M * T)
    (j : U) : T * S j = S j * T := by
  classical
  calc
    _ = (∑ i, S i) * T * S j := by rw [mass_complete hp h, Matrix.one_mul]
    _ = S j * T * S j := by
      rw [Matrix.sum_mul, Matrix.sum_mul, Finset.sum_eq_single j]
      · exact fun i _ ne => mass_off_diag h ht ne
      · simp
    _ = S j * T * (∑ i, S i) := by
      rw [Matrix.mul_sum, Finset.sum_eq_single j]
      · exact fun i _ ne => mass_off_diag h ht ne.symm
      · simp
    _ = _ := by rw [mass_complete hp h, Matrix.mul_one]

end WordFixed

#print axioms WordFixed.mass_complete
#print axioms WordFixed.mass_trace_bound
#print axioms WordFixed.mass_off_diag
#print axioms WordFixed.mass_commute
