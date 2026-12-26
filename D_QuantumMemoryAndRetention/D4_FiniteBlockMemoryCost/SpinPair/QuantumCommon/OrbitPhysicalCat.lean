import QuantumCommon.Policies
import QuantumCat.Basic

/-! Faithful inputs in arbitrary finite coordinates and in QuantumCat. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {h d : ℕ}

theorem orbit_cat_pd_iff (A : Matrix (Fin d) (Fin d) ℂ) :
    QuantumCat.IsPD A ↔ A.PosDef :=
  zero_pd_iff A

theorem orbit_cat_faithful_iff (X : QuantumCat.Experiment h d) :
    QuantumCat.IsFaithfulExperiment X ↔ ∀ i, (X i).PosDef ∧ (X i).trace = 1 :=
  forall_congr' fun i => and_congr (orbit_cat_pd_iff (X i)) Iff.rfl

theorem orbit_cat_valid (X : QuantumCat.Experiment h d)
    (hX : QuantumCat.IsFaithfulExperiment X) : QuantumCat.IsValidExperiment X :=
  hX.isValid

/-- A single relabeling preserves positivity and normalization of every row. -/
theorem cat_faithful_reindex {ι : Type} [Fintype ι] (X : Fin h → Matrix ι ι ℂ)
    (hp : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1) :
    QuantumCat.IsFaithfulExperiment
      (fun i => (X i).submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm) := by
  let e := (Fintype.equivFin ι).symm
  apply (orbit_cat_faithful_iff _).mpr
  intro i
  exact ⟨(hp i).submatrix e.injective, (e.sum_comp (fun j => X i j j)).trans (ht i)⟩

end QuantumCommon
