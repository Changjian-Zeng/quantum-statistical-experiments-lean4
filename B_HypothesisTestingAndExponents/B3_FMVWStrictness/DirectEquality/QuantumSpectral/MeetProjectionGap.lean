import QuantumSpectral.MeetProjectionNorm
import QuantumSpectral.MeetData

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {P Q R X : Space d}

theorem support_kills_iff {B : Space d} (pb : B.PosSemidef) (X : Space d) :
    supportProj B * X = 0 ↔ B * X = 0 := by
  constructor
  · intro hx
    have bs : B * supportProj B = B := by
      simpa only [conjTranspose_mul,(supportProj_isHermitian pb.isHermitian).eq,
        pb.isHermitian.eq] using congrArg Matrix.conjTranspose
          (supportProj_mul_self_psd (moment_isPSD pb))
    rw [← bs,Matrix.mul_assoc,hx,Matrix.mul_zero]
  · intro hx
    have bs : matPosRpow B (-1) * B = supportProj B := by
      calc matPosRpow B (-1) * B = matPosRpow B (-1) * matPosRpow B 1 :=
            congrArg (matPosRpow B (-1) * ·) (matPosRpow_one_eq_self (moment_isPSD pb)).symm
           _ = supportProj B := by
             rw [matPosRpow_mul_matPosRpow pb.isHermitian,neg_add_cancel]
             rfl
    rw [← bs,Matrix.mul_assoc,hx,Matrix.mul_zero]

theorem meet_proj_exists (h : Pᴴ=P) (id : P*P=P) (k : Qᴴ=Q) (ie : Q*Q=Q) :
    ∃ R : Space d, (∀ X, R*X=X ↔ P*X=X ∧ Q*X=X) ∧ Rᴴ=R ∧ R*R=R := by
  let A := (1-P)+(1-Q)
  have pa := (orthogonal_compl_psd h id).add (orthogonal_compl_psd k ie)
  refine ⟨1-supportProj A,?_,?_,orthogonal_compl_idem (supportProj_idem pa.isHermitian)⟩
  · intro X
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_self,support_kills_iff pa]
    refine ⟨orthogonal_kill h id k ie,?_⟩
    rintro ⟨hx,hy⟩
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,hx,hy,sub_self,add_zero]
  · rw [conjTranspose_sub,conjTranspose_one,(supportProj_isHermitian pa.isHermitian).eq]

theorem meet_strict_pair (h : Pᴴ=P) (id : P*P=P) (k : Qᴴ=Q) (ie : Q*Q=Q)
    (eq : ∀ X, R*X=X ↔ P*X=X ∧ Q*X=X) (hz : R*X = 0) (hx : ‖X‖ ≤ 1) :
    ‖(P*Q)*X‖ < 1 := by
  rw [Matrix.mul_assoc]
  by_contra! bad
  have b := orthogonal_norm_le h id (Q*X)
  have q := orthogonal_norm_fixed k ie (hx.trans (bad.trans b))
  rw [q] at bad
  have p := orthogonal_norm_fixed h id (hx.trans bad)
  have z := (eq X).mpr ⟨p,q⟩
  rw [hz] at z
  rw [← z,Matrix.mul_zero,norm_zero] at bad
  exact one_pos.not_ge bad

theorem meet_strict_uniform (h : Pᴴ=P) (id : P*P=P) (k : Qᴴ=Q) (ie : Q*Q=Q)
    (eq : ∀ X, R*X=X ↔ P*X=X ∧ Q*X=X) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ Y : Space d, R*Y = 0 → ‖(P*Q)*Y‖ ≤ c * ‖Y‖ := by
  let K := Metric.closedBall (0:Space d) 1 ∩ {Y | R*Y = 0}
  have ck : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  have nk : K.Nonempty := ⟨0,by simp [K]⟩
  obtain ⟨X,⟨hx,hz⟩,top⟩ := ck.exists_isMaxOn nk
    (show ContinuousOn (fun Y => ‖(P*Q)*Y‖) K by fun_prop)
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have b := meet_strict_pair h id k ie eq hz hx
  let c := (‖(P*Q)*X‖+1)/2
  refine ⟨c,⟨by unfold c; positivity,by unfold c; linarith⟩,?_⟩
  intro Y hy
  by_cases z : Y = 0
  · simp [z]
  have hp := norm_pos_iff.mpr z
  have ny : ‖Y‖⁻¹ • Y ∈ K := by
    simp [K,hy,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  have w : ‖(P*Q)*(‖Y‖⁻¹ • Y)‖ ≤ ‖(P*Q)*X‖ := top ny
  rw [Matrix.mul_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp] at w
  rw [mul_comm]
  exact w.trans (mul_le_mul_of_nonneg_left (by unfold c; linarith) hp.le)

end QuantumSpectral

#print axioms QuantumSpectral.support_kills_iff
#print axioms QuantumSpectral.meet_proj_exists
#print axioms QuantumSpectral.meet_strict_pair
#print axioms QuantumSpectral.meet_strict_uniform
