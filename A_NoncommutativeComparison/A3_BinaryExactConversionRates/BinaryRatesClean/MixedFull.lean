import MixedPrep
import GaugeProduct

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {A Z : Sq J} [Nonempty J]

theorem mixed_point (ha : IsQuantumState A) (p : A.PosDef) (q : Z.PosDef)
    {s : ℝ} (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Point (mixedPrep D ha) X (X ⊗ₖ Z) s (Real.log (gauge s (Z*A*Zᴴ)) / s) := by
  have hs := ha.1.mul_mul_conjTranspose_same Z
  have pd : (Z*A*Zᴴ).PosDef := by
    apply hs.posDef_iff_isUnit.mpr
    rw [q.isHermitian.eq]
    exact (q.isUnit.mul p.isUnit).mul q.isUnit
  have g := gauge_strict pd hu
  intro T ht
  rw [mixed_apply,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    gauge_tensor (ht.mul_mul_conjTranspose_same X) hs hu,neg_mul,mul_div_cancel₀ _ ne,
    exp_neg,exp_log g,mul_comm (gauge s (X*T*Xᴴ)), inv_mul_cancel_left₀ g.ne']
  exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

theorem mixed_full (ha : IsQuantumState A) (p : A.PosDef) (q : Z.PosDef)
    {s : ℝ} (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Full (mixedPrep D ha) X (X ⊗ₖ Z) s (Real.log (gauge s (Z*A*Zᴴ)) / s) := by
  intro I fi di
  refine Point.descend (Γ := mixedPrep (I × D) ha) hu (Equiv.refl (I × D))
    (Equiv.prodAssoc I D J) ?_ ?_
  · intro T
    rw [mixed_apply,mixed_amp]
    rfl
  · rw [kron_assoc]
    exact mixed_point ha p q hu ne ((1:Sq I) ⊗ₖ X)

end AnchorLift
#print axioms AnchorLift.mixed_point
#print axioms AnchorLift.mixed_full
