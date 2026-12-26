import JointColumns
import Writeback

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {Y T P : I → Mat (Fin m)}
  {F : WordFold d n} {C K g ε t r η L : ℝ} {w : I → ℝ}

variable {A : I → Mat (Fin m)}

omit [Fintype I] in
theorem joint_symm (D : JointTable X A T t r) (ht : ∀ i, (T i).IsHermitian)
    (i j : I) : jointBlock X T i j = jointBlock X T j i := by
  have a : (jointBlock X T i j).IsHermitian := by
    rw [← (D i j).proj]
    exact (posSemidef_self_mul_conjTranspose _).isHermitian
  by_cases h : i ≠ j ∧ Commute (X i) (X j)
  · have p : j ≠ i ∧ Commute (X j) (X i) := ⟨Ne.symm h.1,h.2.symm⟩
    rw [← a.eq]
    unfold jointBlock
    rw [ite_eq_left h,ite_eq_left p,conjTranspose_mul,(ht i).eq,(ht j).eq]
  have p : ¬(j ≠ i ∧ Commute (X j) (X i)) := fun v => h ⟨Ne.symm v.1,v.2.symm⟩
  simp [jointBlock,h,p]

theorem incident_sum (Z : I → I → Mat (Fin m)) (i : I)
    (hz : ∀ j, Z j j = 0) :
    (∑ p : Edge I, if p.val.1 = i then Z p.val.1 p.val.2 else 0) +
    (∑ p : Edge I, if p.val.2 = i then Z p.val.2 p.val.1 else 0) = ∑ j, Z i j := by
  rw [subset_sum (fun p : I × I => p.1 < p.2)
    (fun p => if p.1 = i then Z p.1 p.2 else 0), subset_sum (fun p : I × I => p.1 < p.2)
    (fun p => if p.2 = i then Z p.2 p.1 else 0), Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · have u (j : I) :
        (∑ k, if j < k then (if k = i then Z k j else 0) else 0) =
        if j < i then Z i j else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ h
        simp [h]
      simp
    simp only [u]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j
      simp [hz]
    simp [h,not_lt.mpr h.le]
  · intro j _ h
    simp [h]
  simp

abbrev edgeMatrix (D : JointTable X A T t r) :=
  fun p : Edge I => (D p.val.1 p.val.2).U

theorem edge_writeback (D : JointTable X A T t r) (ht : ∀ i, (T i).IsHermitian)
    (i : I) :
    spectralPart (joinFrame (edgeMatrix D)) (fun k => k.1.val.1)
      (fun k => (D k.1.val.1 k.1.val.2).a k.2) i +
    spectralPart (joinFrame (edgeMatrix D)) (fun k => k.1.val.2)
      (fun k => (D k.1.val.1 k.1.val.2).b k.2) i =
      ∑ j, A i * jointBlock X T i j := by
  have hl := joined_part (edgeMatrix D) (fun p => (D p.val.1 p.val.2).a)
    (fun p => A p.val.1) (fun p => (D p.val.1 p.val.2).left) (fun p => p.val.1) i
  have hr := joined_part (edgeMatrix D) (fun p => (D p.val.1 p.val.2).b)
    (fun p => A p.val.2) (fun p => (D p.val.1 p.val.2).right) (fun p => p.val.2) i
  have l (p : Edge I) : frameBlock (edgeMatrix D) p = jointBlock X T p.val.1 p.val.2 :=
    (D p.val.1 p.val.2).proj
  have z (p : Edge I) : frameBlock (edgeMatrix D) p = jointBlock X T p.val.2 p.val.1 :=
    (l p).trans (joint_symm D ht _ _)
  simp only [l] at hl
  simp only [z] at hr
  rw [hl,hr]
  exact incident_sum (fun i j => A i * jointBlock X T i j) i (fun j => by simp [jointBlock])

end MultipleDecisions
