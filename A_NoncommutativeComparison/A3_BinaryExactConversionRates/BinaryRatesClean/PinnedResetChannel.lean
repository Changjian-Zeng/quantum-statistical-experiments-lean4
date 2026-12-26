import PinnedReset

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker

theorem reset_channel {D : Type} [Fintype D] [DecidableEq D] {C : ℝ} (hc : 0 < C)
    (a b r : ℝ) :
    ∃ Φ : CPTPMap (D ⊕ D) (D ⊕ D),
      (∀ A : Sq D, Φ.apply (fromBlocks A 0 0 (C • A)) = fromBlocks A 0 0 (C • A)) ∧
      ∀ (s : ℝ), s < 1 → ResetFactor s a b r C → ∀ X : Sq D,
        Full Φ (fromBlocks (weight (exp a) s X) 0 0 (weight C s X))
          (fromBlocks (weight (exp b) s X) 0 0 (weight (C * exp r) s X)) s 0 := by
  have ps := add_pos one_pos hc
  have p := (div_pos one_pos ps).le
  have q := (div_pos hc ps).le
  have eq : 1/(1+C) + C/(1+C) = 1 := by rw [← add_div, div_self ps.ne']
  refine ⟨(forkChannel D p q eq).comp (foldChannel D), ?_, ?_⟩
  · intro A
    rw [CPTPMap.comp_apply, fold_apply]
    change (forkChannel D p q eq).apply (A + C • A) = _
    rw [show A + C • A = (1+C) • A by rw [add_smul, one_smul],
      fork_apply, smul_smul, smul_smul, div_mul_cancel₀ _ ps.ne', div_mul_cancel₀ _ ps.ne',
      one_smul]
  · intro s hu f X
    have fa := exp_pos a
    have t := add_pos fa hc
    have eq' : exp a/(exp a+C) + C/(exp a+C) = 1 := by rw [← add_div, div_self t.ne']
    have fold := full_fold (div_pos fa t) (div_pos hc t) eq' hu (weight (exp a+C) s X)
    obtain ⟨l, h⟩ := normalized_scales fa hc s X
    rw [l, h] at fold
    simpa only [add_zero] using fold.trans (reset_fork hc hu f X p q eq)

end PinnedRates

#print axioms PinnedRates.reset_channel

