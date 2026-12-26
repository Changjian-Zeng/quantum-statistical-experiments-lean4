import QuantumCommon.GapSource

/-! A noncommuting source contains overlapping directions of distinct slopes. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

/-- The conclusion holds for any simultaneous representation, even with
dependent directions. Equal slopes contribute identical terms in both
products, and orthogonal directions contribute zero. -/
theorem gap_distinct_overlap {I E : Type} [Fintype I] [Fintype E]
    {P Q : Matrix E E ℂ} {v : I → E → ℂ} {w z : I → ℝ}
    (hne : P * Q ≠ Q * P)
    (hP : P = ∑ i, (w i : ℂ) • vecProj (v i))
    (hQ : Q = ∑ i, ((w i * Real.exp (z i) : ℝ) : ℂ) • vecProj (v i)) :
    ∃ i j, z i ≠ z j ∧ star (v i) ⬝ᵥ v j ≠ 0 := by
  by_contra h
  apply hne
  rw [hP,hQ,Matrix.sum_mul,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  by_cases he : z i = z j
  · rw [he]
    congr 1
    ring
  · have hz : star (v i) ⬝ᵥ v j = 0 := Classical.byContradiction fun hn => h ⟨i,j,he,hn⟩
    have hp : vecProj (v i) * vecProj (v j) = 0 := by
      rw [vecProj,vecProj,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,hz,zero_smul]
    rw [hp,smul_zero,smul_zero]

/-- The pair of directions can be chosen once, independently of the tilt. -/
theorem gap_source_pair {E : Type} [Fintype E] [DecidableEq E] {P Q : Matrix E E ℂ}
    (hp : P.PosDef) (hq : Q.PosDef) (hne : P * Q ≠ Q * P) :
    ∃ (v : E → E → ℂ) (w z : E → ℝ), (∀ i, ∑ t, ‖v i t‖ ^ 2 = 1) ∧
      (∀ i, 0 < w i) ∧ P = ∑ i, (w i : ℂ) • vecProj (v i) ∧
      Q = ∑ i, ((w i * Real.exp (z i) : ℝ) : ℂ) • vecProj (v i) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∑ i, w i * Real.exp (s * z i) = commonProfile P Q s) ∧
      ∃ i j, z i ≠ z j ∧ star (v i) ⬝ᵥ v j ≠ 0 := by
  obtain ⟨v,w,z,hv,hw,hP,hQ,hs⟩ := gap_source hp hq
  exact ⟨v,w,z,hv,hw,hP,hQ,hs,gap_distinct_overlap hne hP hQ⟩

end QuantumCommon
