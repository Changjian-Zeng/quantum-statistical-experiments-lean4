import QuantumCommon.Amplify
import QuantumCommon.Control
import QuantumCommon.SignedTest
import QuantumCommon.Select

/-! Realization of a binary choice by padding both successor blocks to the
same length and setting aside a fresh copy for a physical measurement. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}

theorem prepared_pad (hx : ∀ i, IsQuantumState (X i)) {k n : ℕ}
    (h : Exact (fun i => tensorPowerMat (X i) k) Y) (hle : k ≤ n) :
    Exact (fun i => tensorPowerMat (X i) n) Y :=
  exact_trans (discard_power X (fun i => (hx i).2) hle) h

theorem binary_select (hx : ∀ i, IsQuantumState (X i)) (E : Matrix ι ι ℂ)
    (he : BinaryEffect E) : Selectable X (fun i => (E * X i).trace.re) := by
  intro δ _ _ A B ha hb
  obtain ⟨m,_,hm⟩ := ha
  obtain ⟨n,_,hn⟩ := hb
  let r := max m n
  obtain ⟨Φ,hΦ⟩ := prepared_pad hx hm (le_max_left m n)
  obtain ⟨Ψ,hΨ⟩ := prepared_pad hx hn (le_max_right m n)
  obtain ⟨Λ,hΛ⟩ := physical_switch Φ Ψ he.1 he.2
  let e := (stepWord ι r).trans (Equiv.prodComm _ _)
  refine ⟨r+1,Nat.succ_pos _,relabel e (Equiv.refl _) Λ,fun i => ?_⟩
  have heq : tensorPowerMat (X i) (r+1) =
      (tensorPowerMat (X i) r ⊗ₖ X i).submatrix e e := by
    rw [step_tensor]
    ext u v
    exact mul_comm _ _
  have htr : ((1-E) * X i).trace = 1 - (E * X i).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, (hx i).2]
  dsimp only at hΦ hΨ ⊢
  rw [heq, relabel_apply, hΛ, htr, hΦ i, hΨ i, he.trace_real (hx i),
    Complex.ofReal_sub, Complex.ofReal_one]
  rfl

end QuantumCommon
