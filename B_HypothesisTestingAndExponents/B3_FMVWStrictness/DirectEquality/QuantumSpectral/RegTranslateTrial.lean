import QuantumSpectral.RegCong

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


variable {M : Space d} {n : ℕ} {h : ℝ}


theorem reg_pd_tilt (px : X.PosDef) (py : Y.PosDef) :
    (tilt X Y 1).PosDef := by
  let A := matPosRpow X (-1/2)
  have i : Function.Injective A.mulVec := by
    intro v w e
    have k := congrArg (matPosRpow X (1/2)).mulVec e
    unfold A at k
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,neg_div,reg_prod px,Matrix.one_mulVec,
      Matrix.one_mulVec] at k
    exact k
  have k := py.conjTranspose_mul_mul_same i
  unfold A at k
  rw [(isPSD_matPosRpow px.isHermitian _).1.eq] at k
  exact k

theorem reg_trial_tilt (px : X.PosSemidef) {f : Space d → ℝ} (hf : Trial d n f) (a : ℝ) :
    Trial d n (fun Z => f (tilt X Z a)) := by
  obtain ⟨T,pt,v⟩ := hf
  refine ⟨_,tilt_psd (tensor_positive px n) pt a,?_⟩
  intro Z pz
  dsimp only
  rw [v _ (tilt_psd px pz a),← tilt_tensor px pz]
  unfold expectation tilt
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem reg_tilt_id (px : X.PosDef) : tilt X X 1 = 1 := by
  unfold tilt
  conv_lhs => lhs; rhs; rw [← matPosRpow_one_eq_self (moment_isPSD px.posSemidef)]
  rw [matPosRpow_mul_matPosRpow px.isHermitian,show (-1:ℝ)/2 + 1 = 1/2 by ring,neg_div,
    reg_prod px]

theorem reg_trial_transfer (px : X.PosDef)
    (k : ∀ n (f : Space d → ℝ), Trial d n f → f M ≤ f X ^ (1-h) * f Y ^ h) :
    ∀ n (f : Space d → ℝ), Trial d n f →
      f (tilt X M 1) ≤ f 1 ^ (1-h) * f (tilt X Y 1) ^ h := by
  intro n f hf
  have q := k n _ (reg_trial_tilt px.posSemidef hf 1)
  rw [reg_tilt_id px] at q
  exact q

theorem reg_trial_return (px : X.PosDef) (pm : M.PosSemidef)
    (le : tilt X M 1 ≤ matPosRpow (tilt X Y 1) h) : M ≤ relativeArc X Y h := by
  have u : matPosRpow X 0 = 1 := px.isUnit.mul_right_cancel
    (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD px.posSemidef))
  have e := supported_recover px.posSemidef pm (by rw [u,Matrix.one_mul]) 1
  have a := short_conjugate (A := matPosRpow X (1/2)) le
  unfold relativeArc powerArc
  rw [(isPSD_matPosRpow px.isHermitian _).1.eq,e] at a
  rw [(isPSD_matPosRpow px.isHermitian _).1.eq]
  exact a

end QuantumSpectral
#print axioms QuantumSpectral.reg_pd_tilt
#print axioms QuantumSpectral.reg_trial_tilt
#print axioms QuantumSpectral.reg_tilt_id
#print axioms QuantumSpectral.reg_trial_transfer
#print axioms QuantumSpectral.reg_trial_return

