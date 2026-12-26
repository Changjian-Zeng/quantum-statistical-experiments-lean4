import QuantumCommon.WeightProfile

namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

/-- The maximal supported ratio exists and is strictly greater than one
even for a singular positive second input that does not commute. -/
theorem weight_max_noncommuting {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {Q : Matrix ι ι ℂ}
    (hp : ∀ i, 0 < p i) (hq : Q.PosSemidef)
    (hne : diagonal (fun i => (p i : ℂ)) * Q ≠ Q * diagonal (fun i => (p i : ℂ))) :
    ∃ r, maximalRatio p Q r ∧ 1 < r := by
  classical
  let s := Finset.univ.filter (fun z : ι × ι => Q z.1 z.2 ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    have hz : Q = 0 := by
      ext i j
      by_contra hij
      exact h ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
    exact hne (by rw [hz, Matrix.mul_zero, Matrix.zero_mul])
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := Finset.exists_max_image s
    (fun z : ι × ι => p z.1 / p z.2) hs
  have hu (i j : ι) (h : Q i j ≠ 0) : p i / p j ≤ p a / p b :=
    hmax (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨p a / p b, ⟨⟨a,b,(Finset.mem_filter.mp hab).2,rfl⟩, hu⟩, ?_⟩
  by_contra! h
  have hle (i j : ι) (hij : Q i j ≠ 0) : p i ≤ p j :=
    (div_le_one (hp j)).mp ((hu i j hij).trans h)
  apply hne
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hij : Q i j = 0
  · simp [hij]
  have hji : Q j i ≠ 0 := by
    rw [← hq.isHermitian.eq, conjTranspose_apply]
    exact star_ne_zero.mpr hij
  rw [le_antisymm (hle i j hij) (hle j i hji), mul_comm]

end QuantumCommon
