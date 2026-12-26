import LiftDefs

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed WindowBridge Real
open scoped MatrixOrder ComplexOrder

variable {F U : Type} [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]

theorem dual_nonneg (Ψ : CPTPMap F U) {B : Sq U} (b : 0 ≤ B) :
    0 ≤ meanDualApply Ψ B := by
  apply Finset.sum_nonneg
  intro i _
  exact ((Matrix.nonneg_iff_posSemidef.mp b).conjTranspose_mul_mul_same (Ψ.kraus i)).nonneg

theorem mesh_scale {Ψ : CPTPMap F U} {A : ℝ → Sq F} {B : ℝ → Sq U}
    {h r t : ℝ} {e : ℕ} (hp : 0 < h) (ep : 0 < e) (rt : r ≤ t)
    (cap : Real.log e ≤ h * (t-r)) (pa : ∀ s, 0 ≤ A s)
    (pb : ∀ s, 0 ≤ meanDualApply Ψ (B s))
    (m : ∀ s, 0 < s → s < 1 →
      meanDualApply Ψ (B s) ≤ ((e : ℝ) * Real.exp (s*r)) • A s ∧
      A (-s) ≤ ((e : ℝ) * Real.exp (s*r)) • meanDualApply Ψ (B (-s))) :
    WordFixed.Sample Ψ A B h t := by
  intro s hs
  have low : h ≤ s := by
    obtain ⟨k,rfl,_⟩ := hs
    exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith))
  have fac : (e : ℝ) * Real.exp (s*r) ≤ Real.exp (s*t) := by
    have le := cap.trans (mul_le_mul_of_nonneg_right low (sub_nonneg.mpr rt))
    have step : Real.log e + s*r ≤ s*t := by linarith
    simpa only [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr ep)] using Real.exp_le_exp.mpr step
  obtain ⟨l,u⟩ := m s (hp.trans_le low) (RegularBridge.node_range hp hs).2
  constructor
  · have p := l.trans (smul_le_smul_of_nonneg_right fac (pa s))
    have a := smul_le_smul_of_nonneg_left p (Real.exp_pos (-s*t)).le
    have eq : Real.exp (-s*t) * Real.exp (s*t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rwa [smul_smul, eq, one_smul] at a
  · rw [neg_neg]
    exact u.trans (smul_le_smul_of_nonneg_right fac (pb (-s)))

end AnchorLift
#print axioms AnchorLift.dual_nonneg
#print axioms AnchorLift.mesh_scale
