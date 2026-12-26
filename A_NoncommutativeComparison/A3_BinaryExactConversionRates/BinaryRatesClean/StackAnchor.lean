import GridConclusion

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped Kronecker

variable {F U E O : Type} [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    {Ψ : CPTPMap F U} {K : E → Matrix U F ℂ}

omit [DecidableEq E] in
theorem stack_action (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (X : Sq F) :
    Ψ.apply X = ∑ e, K e * X * (K e)ᴴ := by
  have h (M : Sq U) :
      (M * Ψ.apply X).trace = (M * ∑ e, K e * X * (K e)ᴴ).trace := by
    rw [← mean_dual_pairing, dual]
    simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  ext i j : 1
  simpa only [Matrix.trace_single_mul, one_smul] using h (Matrix.single j i 1)

theorem stack_anchor (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (R : Matrix O U ℂ) (X : Sq F) :
    let V := winPsiStack (fun e => R * K e)
    (binChannel_drop O E).apply (V * X * Vᴴ) = R * Ψ.apply X * Rᴴ := by
  intro V
  have a : (binChannel_drop O E).apply (V * X * Vᴴ) =
      ∑ e, (R * K e) * X * (R * K e)ᴴ := by
    ext i j : 1
    rw [binChannel_drop_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, V, winPsiStack, of_apply, conjTranspose_apply]
  rw [a, stack_action dual, Matrix.mul_sum, Matrix.sum_mul]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem stack_exact [Nonempty E] {A : Sq F} {B : Sq O}
    (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (R : Matrix O U ℂ) (h : R * Ψ.apply A * Rᴴ = B) (D : Sq O) :
    let V := winPsiStack (fun e => R * K e)
    Exact ![V * A * Vᴴ, D ⊗ₖ uniformState E] ![B,D] := by
  intro V
  refine ⟨binChannel_drop O E, ?_⟩
  intro i
  fin_cases i
  · exact (stack_anchor dual R A).trans h
  · change (binChannel_drop O E).apply (D ⊗ₖ uniformState E) = D
    rw [binChannel_drop_tensor, uniform_valid.2, one_smul]

end AnchorLift
#print axioms AnchorLift.stack_action
#print axioms AnchorLift.stack_anchor
#print axioms AnchorLift.stack_exact
