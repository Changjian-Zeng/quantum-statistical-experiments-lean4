import CtResetChannel

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

scoped notation "SlotTensor" => (fun {K : Type} {n : ℕ} (A : Fin n → Sq K) =>
  Matrix.of fun x y : Fin n → K => ∏ j, A j (x j) (y j))

scoped notation "LocalDepol" => (fun {K : Type} [Fintype K] (γ : ℝ) (τ A : Sq K) =>
  (1-γ) • A + γ • (Matrix.trace A • τ))

variable {k : ℕ}
omit [Fintype J] [DecidableEq J] in
theorem slot_tensor_succ (A : Fin (k+1) → Sq J) :
    SlotTensor A = (A 0 ⊗ₖ SlotTensor (fun j : Fin k => A j.succ)).submatrix
      (stepWord J k) (stepWord J k) := by
  ext x y
  simp only [Matrix.of_apply,Fin.prod_univ_succ]
  rfl

omit [DecidableEq J] in
theorem slot_tensor_mul (A B : Fin k → Sq J) :
    SlotTensor A * SlotTensor B = SlotTensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype J] [DecidableEq J] in
theorem slot_tensor_star (A : Fin k → Sq J) :
    (SlotTensor A)ᴴ = SlotTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp [star_prod]

omit [Fintype J] [DecidableEq J] in
theorem slot_tensor_scale (A : Fin k → Sq J) (d : Fin k → ℝ) :
    SlotTensor (fun i => (d i)⁻¹ • A i) = (∏ i, d i)⁻¹ • SlotTensor A := by
  ext x y
  simp [Complex.real_smul,prod_mul_distrib]

omit [DecidableEq J] in
theorem slot_tensor_trace (A : Fin k → Sq J) :
    Matrix.trace (SlotTensor A) = ∏ i, (A i).trace := by
  simp only [trace,Matrix.diag,Matrix.of_apply,Fintype.prod_sum]

omit [DecidableEq J] in
theorem slot_tensor_state (A : Fin k → Sq J) (ha : ∀ j, IsQuantumState (A j)) :
    IsQuantumState (SlotTensor A) := by
  induction k with
  | zero =>
    have h : SlotTensor A = 1 := by
      ext x y
      simp [Matrix.one_apply,Subsingleton.elim x y]
    refine ⟨h.symm ▸ Matrix.PosSemidef.one,?_⟩
    rw [slot_tensor_trace]
    simp
  | succ k ih =>
    have ht := ih (fun j => A j.succ) (fun j => ha _)
    refine ⟨?_,by rw [slot_tensor_trace]; exact prod_eq_one (fun i _ => (ha i).2)⟩
    rw [slot_tensor_succ]
    exact ((ha 0).1.kronecker ht.1).submatrix _

omit [DecidableEq J] in
theorem slot_depol_comp {K : Type} [Fintype K] [DecidableEq K]
    {γ b : ℝ} {τ : Sq J} {σ : Sq K} (A : Sq J) (B : Sq K) (D G : CPTPMap K K)
    (hD : D.apply B = (1-b) • G.apply B + b • (B.trace • σ)) :
    LocalDepol γ τ A ⊗ₖ D.apply B =
      ((1-γ) • (A ⊗ₖ D.apply B) +
        (γ*(1-b)) • ((A.trace • τ) ⊗ₖ G.apply B)) +
      (γ*b) • ((A ⊗ₖ B).trace • (τ ⊗ₖ σ)) := by
  rw [trace_kronecker,add_kronecker,smul_kronecker,smul_kronecker,add_assoc]
  congr 1
  rw [hD,kronecker_add,kronecker_smul,kronecker_smul,smul_add γ,smul_smul γ,smul_smul γ,
    kronecker_smul,smul_kronecker (A.trace) τ σ,smul_smul (B.trace),mul_comm (B.trace)]

end CentralTargetRates
