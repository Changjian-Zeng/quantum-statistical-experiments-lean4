import QuantumDivergenceIdentification.Examples
import QuantumDivergenceIdentification.Classification

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed

theorem all_shapes (r : Region) : ∃ x : Rows, shape (profile x) = r := by
  have a := diagonal_state ![1,0] (by intro i; fin_cases i <;> norm_num) (by norm_num)
  have b := diagonal_state ![0,1] (by intro i; fin_cases i <;> norm_num) (by norm_num)
  have c := diagonal_state ![1/2,1/2] (by intro i; fin_cases i <;> norm_num) (by norm_num)
  have d := diagonal_state ![1/3,2/3] (by intro i; fin_cases i <;> norm_num) (by norm_num)
  have j := diagonal_state ![1/2,1/2,0] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
  have k := diagonal_state ![1/2,0,1/2] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
  have left : LinearMap.range (diagLaw ![1,0]).mulVecLin ≤
      LinearMap.range (diagLaw ![1/2,1/2]).mulVecLin :=
    (diag_incl _ _).mpr (by intro i; fin_cases i <;> norm_num)
  have right : ¬LinearMap.range (diagLaw ![1/2,1/2]).mulVecLin ≤
      LinearMap.range (diagLaw ![1,0]).mulVecLin := fun h =>
    (by norm_num : (1:ℝ)/2 ≠ 0) ((diag_incl _ _).mp h 1 rfl)
  cases r with
  | T => exact ⟨Rows.blank,by simp [profile,shape,Rows.blank]⟩
  | S =>
    refine ⟨rowPair c d,?_⟩
    have ne : diagLaw ![1/2,1/2] ≠ diagLaw ![1/3,2/3] := by
      intro h
      have e := congrArg (fun X : Sq (Fin 2) => X 0 0) h
      norm_num [diagLaw] at e
    have u : LinearMap.range (diagLaw ![1/2,1/2]).mulVecLin ≤
        LinearMap.range (diagLaw ![1/3,2/3]).mulVecLin :=
      (diag_incl _ _).mpr (by intro i; fin_cases i <;> norm_num)
    have v : LinearMap.range (diagLaw ![1/3,2/3]).mulVecLin ≤
        LinearMap.range (diagLaw ![1/2,1/2]).mulVecLin :=
      (diag_incl _ _).mpr (by intro i; fin_cases i <;> norm_num)
    unfold shape
    split_ifs with h i j
    · exact (ne h).elim
    · rfl
    · exact (j v).elim
    all_goals exact (i u).elim
  | L =>
    refine ⟨rowPair a c,?_⟩
    have ne : diagLaw ![1,0] ≠ diagLaw ![1/2,1/2] := fun h => right (by rw [h])
    unfold shape
    split_ifs with h i j
    · exact (ne h).elim
    · exact (right j).elim
    · rfl
    all_goals exact (i left).elim
  | R =>
    refine ⟨rowPair c a,?_⟩
    have ne : diagLaw ![1/2,1/2] ≠ diagLaw ![1,0] := fun h => right (by rw [h])
    unfold shape
    split_ifs with h i j
    · exact (ne h).elim
    · exact (right i).elim
    · exact (right i).elim
    · rfl
    all_goals exact (show ¬(profile (rowPair c a)).2.2.1 by assumption) left |>.elim
  | J =>
    let x := rowPair j k
    refine ⟨x,?_⟩
    have l : ¬(profile x).2.1 := fun h =>
      (by norm_num : (1:ℝ)/2 ≠ 0) ((diag_incl ![1/2,1/2,0] ![1/2,0,1/2]).mp h 1 rfl)
    have v : ¬(profile x).2.2.1 := fun h =>
      (by norm_num : (1:ℝ)/2 ≠ 0) ((diag_incl ![1/2,0,1/2] ![1/2,1/2,0]).mp h 2 rfl)
    have m : (profile x).2.2.2.1 :=
      diag_meet ![1/2,1/2,0] ![1/2,0,1/2] 0 (by norm_num) (by norm_num)
    have n : ¬(profile x).1 := fun h => l ((admissible x).1 h).1
    simp [shape,n,l,v,m]
  | N =>
    let x := rowPair a coherent_state
    refine ⟨x,?_⟩
    have m : ¬(profile x).2.2.2.1 := coherent_profile.1
    have z : (profile x).2.2.2.2 := coherent_profile.2
    have h := admissible x
    unfold valid at h
    unfold shape
    split_ifs <;> grind
  | O =>
    let x := rowPair a b
    refine ⟨x,?_⟩
    have z : ¬(profile x).2.2.2.2 := by
      change ¬diagLaw ![1,0] * diagLaw ![0,1] ≠ 0
      rw [not_not,diagLaw,diagLaw,diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
    have h := admissible x
    unfold valid at h
    unfold shape
    split_ifs <;> grind

theorem each_domain (r : Region) :
    ∃ f, Physical f ∧ ∀ y, f y ≠ ⊤ ↔ belongs (profile y) r := by
  obtain ⟨x,rfl⟩ := all_shapes r
  exact realized_domain x

end QuantumDivergenceIdentification
