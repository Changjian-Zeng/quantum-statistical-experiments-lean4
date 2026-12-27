import TangentRestore

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge PinnedRates
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {L I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {b : L} {X Y : L → Sq I} {t : ℝ}

theorem success_maps [Finite L] (Y : Packet L) (b : L) (h : (Y.val b).trace = 1)
    {η : ℝ} (hp : 0 < η) (hu : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
      σ ≤ exp (ε*n) • tensorPowerMat (Y.val b) n →
      ∃ (E : Type) (_ : Fintype E) (S : E → Sq (Fin n → Y.D)),
        (diffApply S σ).PosDef ∧ (tensorPowerMat (Y.val b) n - diffApply S σ).PosDef ∧
        0 < 1 - (diffApply S σ).trace.re ∧ 1 - (diffApply S σ).trace.re ≤ η ∧
        0 ≤ 1 - diffAdj S 1 ∧
        ∀ i, diffApply S (tensorPowerMat (Y.val i) n) ≤
          exp (η/2*n) • tensorPowerMat (Y.val i) n := by
  let δ := η/4
  have pd : 0 < δ := by unfold δ;positivity
  have su : δ < 1/4 := by unfold δ;linarith
  obtain ⟨ε,pe,p⟩ := inverse_core Y b h δ δ pd pd
  refine ⟨ε,pe,?_⟩
  filter_upwards [p,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log 2/δ))]
    with n hn kn
  intro σ hs cap
  have hlog : log 2 ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ pd).mp kn
  let Q := fun i => tensorPowerMat (CFC.sqrt (Y.val i))⁻¹ n
  have pq : ∀ i, (Q i).PosDef := fun i =>
    tensorPowerMat_posDef (form_sqrt_pos (Y.hp i)).inv n
  have hy := tensorPowerMat_isQuantumState (show IsQuantumState (Y.val b) from
    ⟨(Y.hp b).posSemidef,h⟩) n
  obtain ⟨E,fE,K,out,tr,col,test⟩ := hn σ hs cap
  obtain ⟨J,fJ,S,a,c,l,u,d,e⟩ := diff_success Q pq hs hy
    (tensorPowerMat_posDef (Y.hp b) n) pd su hlog K out tr col test
  refine ⟨J,fJ,S,a,c,pd.trans_le l,u.trans (by unfold δ;linarith),
    ((Matrix.PosSemidef.one.smul pd.le).nonneg.trans d),fun i => ?_⟩
  obtain ⟨V,v,w,_⟩ := e i
  rw [show η/2*n = 2*(δ*n) by unfold δ;ring]
  exact transfer_tensor (Y.hp i) n v w

end OrderFamily
