import PhaseRateDouble
import WeakDouble

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open scoped Kronecker

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem split_residue (A T : Sq I) (C V : Sq G) (x y : ℝ) :
    ((A - (1-x) • T) ⊗ₖ V) + ((A-T) ⊗ₖ (C-V)) +
      (T ⊗ₖ (C - (1-y) • V)) = (A ⊗ₖ C) - (1-(x+y)) • (T ⊗ₖ V) := by
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,kroneckerMap_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add]
  ring

def residual (T S A : Sq G) (n : ℕ) (x : ℝ) : Prop :=
  Emits (binaryRows T S) n (tensorPowerMat S (n+1))
    (tensorPowerMat A (n+1) - (1-x) • tensorPowerMat T (n+1))

variable {T S A : Sq G} {n : ℕ} {x y : ℝ}

theorem add_positions (h : ∀ i, IsQuantumState (binaryRows T S i))
    (p : residual T S A n x) (z : residual T S A n 0)
    (q : residual T S A 1 y) (w : residual T S A 1 0) :
    residual T S A (n+2) (x+y) := by
  unfold residual at *
  rw [sub_zero,one_smul] at z w
  have r := emit_kron p (emit_id (binaryRows T S) 2)
  have s := emit_kron (emit_pad h z) w
  have u := emit_kron (emit_id (binaryRows T S) (n+1)) q
  have e := emit_add (emit_add r s) u
  change Emits (binaryRows T S) (n+2) (tensorPowerMat S (n+1) ⊗ₖ tensorPowerMat S 2)
    (((tensorPowerMat A (n+1) - (1-x) • tensorPowerMat T (n+1)) ⊗ₖ tensorPowerMat T 2) +
    ((tensorPowerMat A (n+1) - tensorPowerMat T (n+1)) ⊗ₖ
      (tensorPowerMat A 2 - tensorPowerMat T 2)) +
    (tensorPowerMat T (n+1) ⊗ₖ (tensorPowerMat A 2 - (1-y) • tensorPowerMat T 2))) at e
  rw [split_residue] at e
  rw [tensor_split S (n+1) 2,tensor_split A (n+1) 2,tensor_split T (n+1) 2]
  exact emit_relabel e (splitWord G (n+1) 2)

theorem even_extension (h : ∀ i, IsQuantumState (binaryRows T S i))
    (p : residual T S A 1 y) (w : residual T S A 1 0) (k : ℕ) :
    residual T S A (k*2+1) (((k:ℝ)+1)*y) ∧ residual T S A (k*2+1) 0 := by
  induction k with
  | zero => simpa using And.intro p w
  | succ k ih =>
    rw [Nat.succ_mul, show k*2+2+1=k*2+1+2 by omega, Nat.cast_succ,
      show (((k:ℝ)+1)+1)*y = ((k:ℝ)+1)*y+y by ring]
    exact ⟨add_positions h ih.1 ih.2 p w, by simpa using add_positions h ih.2 ih.2 w w⟩

end ArcRates
#print axioms ArcRates.split_residue
#print axioms ArcRates.residual
#print axioms ArcRates.add_positions
#print axioms ArcRates.even_extension
