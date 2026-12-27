import ChoiAverage
import ChoiCoordinates
import QuantumCommon.Operational

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory StateMixtures
open scoped MatrixOrder ComplexOrder

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
theorem word_symmetry (A : Sq I) (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (tensorPowerMat A n).submatrix (wordsAction _ _ e) (wordsAction _ _ e) =
      tensorPowerMat A n := by
  ext x y : 1
  simp only [Matrix.submatrix_apply,tensorPowerMat_apply]
  exact e.symm.prod_comp (fun j => A (x j) (y j))

/-- The only unknowns are coefficients indexed by two pair-count arrays.
The linear equations are kept in word coordinates. -/
def orbitBlocks (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) : Prop :=
  ∃ z : ChoiLabel (Fin n) I (Fin m) J → ℂ,
    let C : Sq ((Fin n → I) × (Fin m → J)) := ∑ l, z l • indicatorBasis blockCounts l
    C.IsHermitian ∧ (orbitGram (indicatorBasis blockCounts) C).PosSemidef ∧
    ChoiRows (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) C

theorem plain_iff_orbit (X : ι → Sq I) (Y : ι → Sq J) (n m : ℕ) :
    plainBlocks X Y n m ↔ orbitBlocks X Y n m := by
  unfold plainBlocks
  rw [exact_choi_rows]
  constructor
  · rintro ⟨C,hp,h⟩
    let p := blockAction (Fin n) I (Fin m) J
    have he := choi_rows_average p h (fun g => ⟨_,_,rfl,
      fun i => word_symmetry (X i) n g.1,fun i => word_symmetry (Y i) m g.2⟩)
    obtain ⟨⟨z,e⟩,hh,hg⟩ := (choi_coordinates (average p C)).mp
      ⟨average_invariant p C,average_positive p hp⟩
    rw [e] at hh hg he
    exact ⟨z,hh,hg,he⟩
  rintro ⟨z,hh,hg,h⟩
  exact ⟨_,((choi_coordinates _).mpr ⟨⟨z,rfl⟩,hh,hg⟩).2,h⟩

theorem orbit_relation (X : ι → Sq I) (Y : ι → Sq J) :
    plainBlocks X Y = orbitBlocks X Y :=
  funext fun n => funext fun m => propext (plain_iff_orbit X Y n m)

end QuantumCommon
