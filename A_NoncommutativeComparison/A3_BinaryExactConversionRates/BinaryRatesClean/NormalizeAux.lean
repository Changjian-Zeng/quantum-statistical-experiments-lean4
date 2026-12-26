import MixedFull

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J]

theorem normalize_aux [Nonempty J] {H : Sq J} {X : Sq D} {Y : Sq O}
    {Φ : CPTPMap (D × J) (O × J)} (p : H.PosDef)
    (a : Φ.apply (X ⊗ₖ H) = Y ⊗ₖ H) :
    ∃ A : Sq J, A.PosDef ∧ IsQuantumState A ∧ Φ.apply (X ⊗ₖ A) = Y ⊗ₖ A := by
  have ht := p.trace_pos
  have pd := p.smul (show (0 : ℂ) < H.trace⁻¹ by
    have hr := (Complex.pos_iff.mp ht).1
    have e : H.trace = (H.trace.re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp p.posSemidef.trace_nonneg).2.symm
    rw [e]
    exact_mod_cast inv_pos.mpr hr)
  refine ⟨H.trace⁻¹ • H, pd, ⟨pd.posSemidef, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  · rw [kronecker_smul,kronecker_smul,CPTPMap.apply_smul,a]

end AnchorLift
#print axioms AnchorLift.normalize_aux
