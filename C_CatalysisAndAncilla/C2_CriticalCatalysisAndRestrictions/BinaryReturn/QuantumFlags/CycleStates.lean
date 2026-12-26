import QuantumFlags.CommonChannel
import ZeroInterDuality.Basic

/-! Reindex the two experiments on finite ordinals. Faithfulness implies
strictly positive trace overlap for every pair of rows, including equal rows. -/
noncomputable section
namespace QuantumFlags
open Matrix ZeroInterDuality
open scoped ComplexOrder

def flatExperiment {I : Type} {n : ℕ} (e : Fin n ≃ I) (X Y : Matrix I I ℂ) :
    Experiment 2 n := ![X.submatrix e e, Y.submatrix e e]

def sourceIndex : Fin 10 ≃ SourceSpace := (@finProdFinEquiv 2 5).symm

def flatSource : Experiment 2 10 := flatExperiment sourceIndex sourceLeft sourceRight

def flatTarget : Experiment 2 5 :=
  flatExperiment (Equiv.refl (Fin 5)) (target P) (target Q)

private theorem flat_properties {I : Type} [Fintype I] {n : ℕ} (hn : 0 < n)
    (e : Fin n ≃ I) (X Y : Matrix I I ℂ)
    (hx : X.PosDef) (tx : X.trace = 1) (hy : Y.PosDef) (ty : Y.trace = 1) :
    IsFaithfulExperiment (flatExperiment e X Y) ∧
    IsPairwiseNonOrthogonal (flatExperiment e X Y) := by
  let E := flatExperiment e X Y
  have rows (i : Fin 2) : (E i).PosDef ∧ (E i).trace = 1 := by
    fin_cases i
    · exact ⟨hx.submatrix e.injective, (e.sum_comp (fun j => X j j)).trans tx⟩
    · exact ⟨hy.submatrix e.injective, (e.sum_comp (fun j => Y j j)).trans ty⟩
  have faithful : IsFaithfulExperiment E := by
    intro i
    obtain ⟨hp,ht⟩ := rows i
    exact ⟨⟨hp.isHermitian, fun _ hv => (Complex.pos_iff.mp (hp.dotProduct_mulVec_pos hv)).1⟩,ht⟩
  refine ⟨faithful,hn,faithful.isValid,?_⟩
  intro i j
  apply trace_positive_effect (rows i).1 (rows j).1.posSemidef
  intro hz
  have h := (rows j).2
  rw [hz, Matrix.trace_zero] at h
  exact zero_ne_one h

private theorem source_properties :
    IsFaithfulExperiment flatSource ∧ IsPairwiseNonOrthogonal flatSource :=
  flat_properties (by decide) sourceIndex sourceLeft sourceRight
    source_positive.1 source_traces.1 source_positive.2 source_traces.2

private theorem target_properties :
    IsFaithfulExperiment flatTarget ∧ IsPairwiseNonOrthogonal flatTarget :=
  flat_properties (by decide) (Equiv.refl (Fin 5)) (target P) (target Q)
    target_states.1 target_states.2.1 target_states.2.2.1 target_states.2.2.2

theorem flat_source_faithful : IsFaithfulExperiment flatSource := source_properties.1

theorem flat_target_faithful : IsFaithfulExperiment flatTarget := target_properties.1

theorem flat_source_valid : IsPairwiseNonOrthogonal flatSource := source_properties.2

theorem flat_target_valid : IsPairwiseNonOrthogonal flatTarget := target_properties.2

end QuantumFlags
