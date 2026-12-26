import SupportRateTests

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {G : Type} [Fintype G] [DecidableEq G] {B : Fin 2 → Sq G}

theorem meet_overlap (hy : ∀ i, IsQuantumState (B i)) (hm : HasMeet B) : B 0 * B 1 ≠ 0 :=
  (product_crosses hy).mpr
    (crosses_weaken ((meet_crosses B).mp hm) (Set.subset_univ _) (Set.subset_univ _))

theorem meet_of_row (hy : ∀ i, IsQuantumState (B i)) (j : Fin 2)
    (h : ∀ i, LinearMap.range (B j).mulVecLin ≤ LinearMap.range (B i).mulVecLin) :
    HasMeet B := by
  have ne : ∃ x : G → ℂ, B j *ᵥ x ≠ 0 := by
    by_contra! f
    have eq : B j = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [f, Matrix.zero_mulVec]
    have tr := (hy j).2
    rw [eq, Matrix.trace_zero] at tr
    exact zero_ne_one tr
  obtain ⟨x, hx⟩ := ne
  have r : B j *ᵥ x ∈ LinearMap.range (B j).mulVecLin := ⟨x, rfl⟩
  exact ⟨B j *ᵥ x, hx, arcOrbitProj_fix (h 0 r), arcOrbitProj_fix (h 1 r)⟩

theorem meet_of_sub (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (B 1).mulVecLin ≤ LinearMap.range (B 0).mulVecLin) : HasMeet B := by
  apply meet_of_row hy 1
  intro i
  fin_cases i
  · exact h
  · exact le_rfl

theorem meet_of_sub_rev (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (B 0).mulVecLin ≤ LinearMap.range (B 1).mulVecLin) : HasMeet B := by
  apply meet_of_row hy 0
  intro i
  fin_cases i
  · exact le_rfl
  · exact h

end ArcRates
#print axioms ArcRates.meet_overlap
#print axioms ArcRates.meet_of_row
#print axioms ArcRates.meet_of_sub
#print axioms ArcRates.meet_of_sub_rev
