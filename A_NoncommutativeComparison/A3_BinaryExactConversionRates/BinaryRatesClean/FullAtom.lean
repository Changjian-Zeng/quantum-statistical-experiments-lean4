import FullAtomTrace

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid CongruentForms RayForms NearForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem full_compress {n : ℕ} {J : Matrix E (Fin n → D) ℂ} (hj : J ≠ 0) :
    (J * symColumn D n)ᴴ * (J * symColumn D n) ≤
      (J * Jᴴ).trace.re • (1 : Sq ↥(typeSet D n)) := by
  have p := (Matrix.le_iff.mp (full_gram hj).2).conjTranspose_mul_mul_same (symColumn D n)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, sym_iso] at p
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using p

theorem full_slot {A : Sq D} {B : Sq E} (ha : A.PosDef) (hb : B.PosDef)
    {n : ℕ} {J : Matrix (Fin n → E) (Fin n → D) ℂ} (hj : J ≠ 0) :
    0 < (J * tensorPowerMat A n * Jᴴ * (tensorPowerMat B n)⁻¹).trace.re ∧
      (J * symColumn D n) * symAct A n * (J * symColumn D n)ᴴ ≤
      (J * tensorPowerMat A n * Jᴴ * (tensorPowerMat B n)⁻¹).trace.re • tensorPowerMat B n := by
  obtain ⟨pos, le⟩ := full_trace_order (tensorPowerMat_posDef ha n) (tensorPowerMat_posDef hb n) hj
  refine ⟨pos, le_trans ?_ le⟩
  have p := (Matrix.le_iff.mp (column_order ha n)).mul_mul_conjTranspose_same J
  rw [Matrix.mul_sub, Matrix.sub_mul] at p
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using Matrix.le_iff.mpr p

theorem full_atom {L : Type} [Fintype L] (c : L → ℝ) (X Y : Packet L) (n : ℕ)
    (J : Matrix (Fin n → Y.D) (Fin n → X.D) ℂ) (hj : J ≠ 0) :
    ∃ w : Atom c X Y n, w.U = J * symColumn X.D n ∧ w.b = (J * Jᴴ).trace.re ∧
      ∀ i, w.s i = (J * tensorPowerMat (X.val i) n * Jᴴ * (tensorPowerMat (Y.val i) n)⁻¹).trace.re := by
  let s (i : L) :=
    (J * tensorPowerMat (X.val i) n * Jᴴ * (tensorPowerMat (Y.val i) n)⁻¹).trace.re
  have k (i : L) := full_slot (X.hp i) (Y.hp i) hj
  have hs : ∀ i, 0 < s i := fun i => (k i).1
  exact ⟨⟨J * symColumn X.D n, (J * Jᴴ).trace.re, s, (full_gram hj).1,
    full_compress hj, fun i => (hs i).le, fun i => (k i).2, weight_pos c hs⟩,
    rfl, rfl, fun _ => rfl⟩

end TargetForms

#print axioms TargetForms.full_compress
#print axioms TargetForms.full_slot
#print axioms TargetForms.full_atom
