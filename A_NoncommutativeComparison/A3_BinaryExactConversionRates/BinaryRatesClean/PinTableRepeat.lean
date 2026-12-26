import PinTableUnit
import PinnedRelease

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

open AnchorLift JointGrid
variable {D O J : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J]

theorem weighted_apply (Φ : CPTPMap D O) {U V : Sq D} (h : U ≤ V) :
    Φ.apply U ≤ Φ.apply V := by
  rw [Matrix.le_iff,← Φ.apply_sub]
  exact Φ.apply_posSemidef (Matrix.le_iff.mp h)

theorem weighted_matrix {U V : Sq D} (h : U ≤ V) {A : Sq J} (p : A.PosSemidef)
    (e : O ≃ (J × D)) : (A ⊗ₖ U).submatrix e e ≤ (A ⊗ₖ V).submatrix e e := by
  have f : (A ⊗ₖ (V-U)).submatrix e e =
      (A ⊗ₖ V).submatrix e e - (A ⊗ₖ U).submatrix e e := by
    ext i j : 1
    simp only [submatrix_apply,kroneckerMap_apply,Matrix.sub_apply,mul_sub]
  rw [Matrix.le_iff, ← f]
  exact (p.kronecker (Matrix.le_iff.mp h)).submatrix e

theorem weighted_repeat {U : Sq D} {V : Sq O} {A : Sq J}
    (p : U.PosSemidef) (q : V.PosSemidef)
    {Φ : CPTPMap (D × J) (O × J)} (a : Φ.apply (U ⊗ₖ A) ≤ V ⊗ₖ A) (n : ℕ) :
    (iterateAux Φ n).apply (tensorPowerMat U n ⊗ₖ A) ≤ tensorPowerMat V n ⊗ₖ A := by
  induction n with
  | zero =>
    rw [iterateAux,empty_tensor,empty_tensor,relabel_apply,CPTPMap.id_apply]
  | succ n ih =>
    rw [iterateAux,CPTPMap.comp_apply,rotate_tensor U,peel_tensor V,relabel_apply,amp_kron]
    apply le_trans (weighted_apply _ (weighted_matrix a (tensorPowerMat_posSemidef p n) _))
    rw [exchange_tensor]
    have h := relabel_apply (Equiv.refl _) (peel O J n) (amp O (iterateAux Φ n))
      (V ⊗ₖ (tensorPowerMat U n ⊗ₖ A))
    rw [amp_kron] at h
    exact h.le.trans (weighted_matrix ih q _)

theorem weighted_normalize [Nonempty J] {H : Sq J} {U : Sq D} {V : Sq O}
    {Φ : CPTPMap (D × J) (O × J)} (p : H.PosDef)
    (a : Φ.apply (U ⊗ₖ H) ≤ V ⊗ₖ H) :
    ∃ A : Sq J, A.PosDef ∧ IsQuantumState A ∧ Φ.apply (U ⊗ₖ A) ≤ V ⊗ₖ A := by
  have ht := p.trace_pos
  have pr := (Complex.pos_iff.mp ht).1
  have e : H.trace = (H.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp p.posSemidef.trace_nonneg).2.symm
  have pd := p.smul (inv_pos.mpr pr)
  refine ⟨H.trace.re⁻¹ • H, pd, ⟨pd.posSemidef, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, Complex.real_smul,Complex.ofReal_inv,← e,inv_mul_cancel₀ ht.ne']
  · rw [kronecker_smul, kronecker_smul, ← Complex.coe_smul,Φ.apply_smul,Complex.coe_smul]
    exact smul_le_smul_of_nonneg_left a (inv_pos.mpr pr).le

end PinnedRates
#print axioms PinnedRates.weighted_apply
#print axioms PinnedRates.weighted_matrix
#print axioms PinnedRates.weighted_repeat
#print axioms PinnedRates.weighted_normalize
