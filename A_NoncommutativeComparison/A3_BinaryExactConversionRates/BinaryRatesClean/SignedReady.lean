import WeakEstimate
import JointBlock
import LabelBridge

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker

variable {H O F : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] {X : Sq H} {B : Sq O} {J : Matrix H F ℂ} {V : Matrix O F ℂ}
    {C t δ : ℝ}

omit [DecidableEq O] [Fintype F] in
theorem signed_ready (h : SpectralSupport X B J V C t)
    (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) (p : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ Supported X B J V t δ R := by
  obtain ⟨W,fw,dw,P,Y,T,hp,hb,pt,hy,U,L,fu,fl,v,w,E,Q,hx,hy',he,hq,_,_,hm⟩ := h
  have tv : Tᴴ * T = 1 := by
    rw [← pt, conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul] at hv
    exact hv
  obtain ⟨f,R,r,hs,lo,hi⟩ := finite_test (label v 0) (label w t) p
  refine ⟨R,r,W,fw,dw,P,Y,T,hp,hb,pt,hy,U,L,fu,fl,
    v,w,E,Q,f,hx,hy',he,hq,?_,hs,lo,hi⟩
  intro s es ne
  rw [mean_power (effect_sum hq tv) hy'.pos t s ne, mean_power (effect_sum he hj) hx.pos 0 s ne,
    mul_zero,exp_zero,one_smul, ← sub_nonneg, ← smul_sub, sub_sub_sub_cancel_right]
  exact hm s es ne

theorem signed_estimate (h : SpectralSupport X B J V C t)
    (hx : IsQuantumState X) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1) (p : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ∃ U : Matrix (Fin k → O) (Fin k → H) ℂ,
      U * rect J k = rect V k ∧ (1 - U*Uᴴ).PosSemidef ∧
      U * tensorPowerMat X k * Uᴴ ≤ Real.exp ((k:ℝ)*δ+2*R+k*t) • tensorPowerMat B k := by
  obtain ⟨R,r,g⟩ := signed_ready h hj hv p
  exact ⟨R,r,supported_estimate g hx hj hv⟩

end AnchorLift
#print axioms AnchorLift.signed_ready
#print axioms AnchorLift.signed_estimate
