import QuantumCommon.WinFacePower
import QuantumCommon.MeanFrameSupportMetric

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


omit [Fintype G] [DecidableEq G] in
theorem winPower_eq {A : Sq I} (ha : A.PosDef) (J : Matrix I G ℂ) (s : ℝ) :
    winPower ha J s = Jᴴ * mpow A (-s) * J := by
  rw [winPower,binEffects_eval,mpow_eq ha.1,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

def WinFace.column (u : WinFace X) := u.U * u.J

theorem winFace_read (u : WinFace X) (hx : (X 0).PosSemidef) (s : ℝ) :
    winPower u.weakPos u.J s = u.columnᴴ * mpow (X 0) (-s) * u.column := by
  have hi : X 0 * u.U = u.U * u.weak := by
    rw [WinFace.weak,← Matrix.mul_assoc,← Matrix.mul_assoc,u.fixed]
  have h := frame_intertwine_mpow hx.1 u.weakPos.1 hi (-s)
  rw [winPower_eq,WinFace.column,conjTranspose_mul]
  change u.Jᴴ * mpow u.weak (-s) * u.J = _
  rw [Matrix.mul_assoc _ (mpow _ _) (u.U * u.J),← Matrix.mul_assoc (mpow _ _),h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u.Uᴴ u.U, u.hu, Matrix.one_mul,WinFace.weak,Matrix.mul_assoc _ (X 0) u.U]

/-- The tests use powers on the original, possibly singular, input rows. -/
def WinMeets (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W) (c : ℝ) : Prop :=
  Ψ.apply u.core = v.core ∧ 1 ≤ c ∧ ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s ≠ 0 →
    (s⁻¹ • (u.columnᴴ * mpow (X 0) (-s) * u.column -
      (c^(-s)) • meanDualApply Ψ (v.columnᴴ * mpow (Y 0) (-s) * v.column))).PosSemidef

def winFace_joint (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace (fun i => tensorPowerMat (X i) n))
    (v : WinFace (fun i => tensorPowerMat (Y i) m))
    (Ψ : CPTPMap u.W v.W) (h : WinMeets u v Ψ c) : WinJoint X Y n m c := by
  have ht := winFace_full u (fun i => tensorPowerMat_isQuantumState (hx i) n)
  have hr := winFace_full v (fun i => tensorPowerMat_isQuantumState (hy i) m)
  refine ⟨u.H,v.H,u.W,v.W,u.weak,v.weak,u.core,u.J,v.J,Ψ,
    ht.1,hr.1,u.hj,v.hj,h.2.1,ht.2.2.1,?_,?_⟩
  · rw [h.1]
    exact hr.2.2.2
  · intro s hs ht' hn
    change (s⁻¹ • (winPower u.weakPos u.J s -
      (c^(-s)) • meanDualApply Ψ (winPower v.weakPos v.J s))).PosSemidef
    rw [winFace_read u (tensorPowerMat_isQuantumState (hx 0) n).1,
        winFace_read v (tensorPowerMat_isQuantumState (hy 0) m).1]
    exact h.2.2 s hs ht' hn

end QuantumCommon
