import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {a b : ℝ}

def forkChannel (D : Type) [Fintype D] [DecidableEq D]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : CPTPMap D (D ⊕ D) where
  krausLen := 2
  kraus := ![Real.sqrt a • fcLeft D D, Real.sqrt b • fcRight D D]
  trace_preserving := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      fcLeft_iso, fcRight_iso, smul_smul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb,
      ← add_smul, hab, one_smul]

def foldChannel (D : Type) [Fintype D] [DecidableEq D] : CPTPMap (D ⊕ D) D where
  krausLen := 2
  kraus := ![(fcLeft D D)ᴴ, (fcRight D D)ᴴ]
  trace_preserving := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      conjTranspose_conjTranspose, fcLeft_add_right]

theorem fork_apply (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X : Sq D) :
    (forkChannel D ha hb hab).apply X = fromBlocks (a • X) 0 0 (b • X) := by
  let K := ![Real.sqrt a • fcLeft D D, Real.sqrt b • fcRight D D]
  change (∑ r : Fin 2, K r * X * (K r)ᴴ) = _
  rw [jdAct_split]
  simp only [K, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

theorem fold_apply (Y : Sq (D ⊕ D)) :
    (foldChannel D).apply Y = Y.toBlocks₁₁ + Y.toBlocks₂₂ := by
  let K := ![(fcLeft D D)ᴴ, (fcRight D D)ᴴ]
  change (∑ r : Fin 2, K r * Y * (K r)ᴴ) = _
  simp only [K, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_conjTranspose]
  ext i j : 1
  simp [Matrix.mul_apply, Fintype.sum_sum_type, fcLeft, fcRight, Matrix.one_apply, ite_mul,
    mul_ite]
  rfl

theorem fork_amp (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X : Sq (I × D)) :
    let f := (Equiv.prodSumDistrib I D D).symm
    ((amp I (forkChannel D ha hb hab)).apply X).submatrix f f =
      fromBlocks (a • X) 0 0 (b • X) := by
  intro f
  ext (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) : 1 <;>
    dsimp only [f, Matrix.submatrix_apply] <;>
    rw [amp_apply, fork_apply] <;> rfl

theorem fork_amp_apply (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X : Sq (I × D)) :
    let e := Equiv.prodSumDistrib I D D
    (amp I (forkChannel D ha hb hab)).apply X =
      (fromBlocks (a • X) 0 0 (b • X)).submatrix e e := by
  intro e
  ext ⟨i,u|u⟩ ⟨j,v|v⟩ : 1 <;> rw [amp_apply, fork_apply] <;> rfl

theorem fold_amp (Y : Sq (I × (D ⊕ D))) :
    let f := (Equiv.prodSumDistrib I D D).symm
    (amp I (foldChannel D)).apply Y =
      (Y.submatrix f f).toBlocks₁₁ + (Y.submatrix f f).toBlocks₂₂ := by
  intro f
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  rw [amp_apply, fold_apply]
  rfl

theorem fold_amp_apply (Y : Sq ((I × D) ⊕ (I × D))) :
    let e := Equiv.prodSumDistrib I D D
    (amp I (foldChannel D)).apply (Y.submatrix e e) = Y.toBlocks₁₁ + Y.toBlocks₂₂ := by
  intro e
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  rw [amp_apply, fold_apply]
  rfl

end JointLift
#print axioms JointLift.forkChannel
#print axioms JointLift.foldChannel
#print axioms JointLift.fork_apply
#print axioms JointLift.fold_apply
#print axioms JointLift.fork_amp
#print axioms JointLift.fork_amp_apply
#print axioms JointLift.fold_amp
#print axioms JointLift.fold_amp_apply
