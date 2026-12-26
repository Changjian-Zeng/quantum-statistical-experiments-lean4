import QuantumCommon.TaskRecord

/-! Finite completely positive instruments and refinement of their classical labels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {T F : Type} {Z : T → Type} [Fintype F] [DecidableEq F] [∀ t, Fintype (Z t)]

/-- An instrument with a finite classical output and a common quantum output dimension.
A single family of completely positive maps precedes the choice of task. -/
def cpTaskRecord (P Q : Matrix F F ℂ) (d : ℕ) (X Y : (t : T) → Z t → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → CPMap F (Fin d)),
    (∑ j, (A j).krausSum = 1) ∧
    ∀ t, ∃ M : J → Z t → Matrix (Fin d) (Fin d) ℂ,
      (∀ j i, (M j i).PosSemidef) ∧ (∀ j, ∑ i, M j i = 1) ∧
      (fun i => ∑ j, testRow (M j) ((A j).apply P) i) = X t ∧
      (fun i => ∑ j, testRow (M j) ((A j).apply Q) i) = Y t

/-- Refinement records the Kraus index before the task is known. The decoder
can ignore this extra label, so neither the dimension nor the two laws change. -/
theorem cp_task_iff {P Q : Matrix F F ℂ} {d : ℕ} {X Y : (t : T) → Z t → ℝ} :
    cpTaskRecord P Q d X Y ↔ taskRecord P Q d X Y := by
  constructor
  · rintro ⟨J,inst,A,ha,h⟩
    let B : (Σ j, Fin (A j).krausLen) → Matrix (Fin d) F ℂ :=
      fun t => (A t.1).kraus t.2
    refine ⟨(Σ j, Fin (A j).krausLen),inferInstance,B,?_,?_⟩
    · rw [Fintype.sum_sigma]
      exact ha
    intro t
    obtain ⟨M,hm,hs,hP,hQ⟩ := h t
    have he (R : Matrix F F ℂ) : recordLaw B R (fun z => M z.1) =
        fun i => ∑ j, testRow (M j) ((A j).apply R) i := by
      funext i
      simp only [recordLaw, B, Fintype.sum_sigma, testRow, CPMap.apply, Matrix.mul_sum,
        Matrix.trace_sum, Complex.re_sum]
    exact ⟨fun z => M z.1,fun z => hm z.1,fun z => hs z.1,(he P).trans hP,(he Q).trans hQ⟩
  · rintro ⟨J,inst,A,ha,h⟩
    let B : J → CPMap F (Fin d) := fun j => ⟨1, fun _ => A j⟩
    refine ⟨J,inst,B,?_,?_⟩
    · simpa only [B,CPMap.krausSum,Fin.sum_univ_one] using ha
    intro t
    obtain ⟨M,hm,hs,hP,hQ⟩ := h t
    have he (R : Matrix F F ℂ) : (fun i => ∑ j, testRow (M j) ((B j).apply R) i) =
        recordLaw A R M := by
      funext i
      simp only [recordLaw, B, CPMap.apply, Fin.sum_univ_one]
    exact ⟨M,hm,hs,(he P).trans hP,(he Q).trans hQ⟩

end QuantumCommon
