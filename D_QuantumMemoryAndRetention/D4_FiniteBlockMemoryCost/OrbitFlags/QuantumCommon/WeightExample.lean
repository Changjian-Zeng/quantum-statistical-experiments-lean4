import QuantumCommon.OrbitEntries

/-! Two faithful binary experiments with ratios two and three. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

private def commonQubitRow : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1/2,1/4;1/4,1/2]

def twoPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![orbitDiag ![2/3,1/3],commonQubitRow]

def threePair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![orbitDiag ![3/4,1/4],commonQubitRow]

private theorem common_qubit_pos : commonQubitRow.PosDef := by
  let v : Fin 2 → ℂ := fun _ => 1/2
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun _ => 1/4)
  have ha : A.PosDef := Matrix.PosDef.diagonal fun _ => by
    norm_num [Complex.pos_iff]
  have he : commonQubitRow = A + vecProj v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [commonQubitRow,A,v,vecProj,vecMulVec_apply,Matrix.diagonal_apply]
  rw [he]
  exact ha.add_posSemidef (vecProj_posSemidef v)

private theorem example_pair_spec (p : Fin 2 → ℝ) (r : ℝ)
    (hp : 0 < p 1) (hlt : p 1 < p 0) (he : p 0 / p 1 = r) (ht : p 0 + p 1 = 1) :
    let X := ![orbitDiag p,commonQubitRow]
    (∀ i, (X i).PosDef) ∧ (∀ i, (X i).trace = 1) ∧
      ∃ w : Fin 2 → ℝ, X 0 = orbitDiag w ∧ 0 < w 1 ∧ w 1 < w 0 ∧
        w 0 / w 1 = r ∧ X 1 0 1 ≠ 0 ∧ ∀ i, X 1 i 0 ≠ 0 := by
  dsimp only
  refine ⟨Fin.forall_fin_two.mpr ⟨?_,common_qubit_pos⟩,Fin.forall_fin_two.mpr ⟨?_,?_⟩,
    p,rfl,hp,hlt,he,?_,?_⟩
  · have h : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨hp.trans hlt,hp⟩
    exact Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨h i,rfl⟩
  · change (orbitDiag p).trace = 1
    simp only [orbitDiag,Matrix.trace,Matrix.diag,Fin.sum_univ_two,diagonal_apply_eq,
      ← Complex.ofReal_add,ht,Complex.ofReal_one]
  · change commonQubitRow.trace = 1
    norm_num [commonQubitRow,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  · change commonQubitRow 0 1 ≠ 0
    norm_num [commonQubitRow]
  · intro i
    change commonQubitRow i 0 ≠ 0
    fin_cases i <;> norm_num [commonQubitRow]

theorem twoPair_spec :
    (∀ i, (twoPair i).PosDef) ∧ (∀ i, (twoPair i).trace = 1) ∧
      ∃ p : Fin 2 → ℝ, twoPair 0 = orbitDiag p ∧ 0 < p 1 ∧ p 1 < p 0 ∧
        p 0 / p 1 = 2 ∧ twoPair 1 0 1 ≠ 0 ∧ ∀ i, twoPair 1 i 0 ≠ 0 := by
  exact example_pair_spec ![2/3,1/3] 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem threePair_spec :
    (∀ i, (threePair i).PosDef) ∧ (∀ i, (threePair i).trace = 1) ∧
      ∃ p : Fin 2 → ℝ, threePair 0 = orbitDiag p ∧ 0 < p 1 ∧ p 1 < p 0 ∧
        p 0 / p 1 = 3 ∧ threePair 1 0 1 ≠ 0 ∧ ∀ i, threePair 1 i 0 ≠ 0 := by
  exact example_pair_spec ![3/4,1/4] 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end QuantumCommon
