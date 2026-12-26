import BridgeAudit

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem kraus_choice [Nonempty I] (Ψ : CPTPMap I U) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (K : E → Matrix U I ℂ), Fintype.card E ≤ Fintype.card I * Fintype.card U ∧
      (∑ e, (K e)ᴴ * K e) = 1 ∧ ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e := by
  obtain ⟨Φ,len,eq⟩ := (winKrausCount_least Ψ).1
  refine ⟨Fin Φ.krausLen,inferInstance,inferInstance,Fin.pos_iff_nonempty.mp (winKraus_pos Φ),
    Φ.kraus,?_,Φ.trace_preserving,fun M => (winPsiDual_eq eq M).symm⟩
  rw [Fintype.card_fin,len,← Fintype.card_prod]
  exact (winKrausCount_le Ψ).trans (min_le_left _ _)

variable {E W L : Type} [Fintype E] [Fintype W] [Fintype L]
    {Ψ : CPTPMap I U} {K : E → Matrix U I ℂ}

theorem kraus_eval (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (T : Matrix W U ℂ) (Q : L → Sq W) (v : L → ℝ) :
    meanDualApply Ψ (binEval (effect T Q) v) =
      binEval (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)) v := by
  rw [dual]
  simp only [binEval,effect,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,
    Matrix.mul_smul,Matrix.smul_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem kraus_expo (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (T : Matrix W U ℂ) (Q : L → Sq W) (x : L → ℝ) (s : ℝ) :
    meanDualApply Ψ (expo (effect T Q) x s) =
      expo (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)) x s :=
  kraus_eval dual T Q (fun j => Real.exp (s*x j))

theorem kraus_power (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (T : Matrix W U ℂ) (Q : L → Sq W) (x : L → ℝ) (s : ℝ) :
    meanDualApply Ψ (powerSum (effect T Q) x s) =
      powerSum (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)) x s :=
  kraus_eval dual T Q (fun j => (x j)^(-s))

end RegularBridge
#print axioms RegularBridge.kraus_choice
#print axioms RegularBridge.kraus_eval
#print axioms RegularBridge.kraus_expo
#print axioms RegularBridge.kraus_power
