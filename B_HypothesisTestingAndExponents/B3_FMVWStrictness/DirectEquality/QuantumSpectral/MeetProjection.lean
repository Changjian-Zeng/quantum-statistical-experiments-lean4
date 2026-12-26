import QuantumSpectral.MeetProjectionGap

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {P Q R X : Space d}

theorem meet_iter_residual {A : Space d} {c : ℝ} (hc : 0 < c)
    (h : Rᴴ=R) (id : R*R=R) (ar : A*R=R) (ra : R*A=R)
    (bound : ∀ Y : Space d, R*Y=0 → ‖A*Y‖ ≤ c*‖Y‖) (n : ℕ) (Y : Space d) :
    ‖A^n * Y - R*Y‖ ≤ c^n * ‖Y‖ := by
  have rp (m : ℕ) : R*A^m=R := by
    induction m with
    | zero => rw [pow_zero,Matrix.mul_one]
    | succ l ih => rw [pow_succ,← Matrix.mul_assoc,ih,ra]
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,← Matrix.sub_mul,one_mul]
    exact orthogonal_norm_le (show (1-R)ᴴ=1-R by rw [conjTranspose_sub,conjTranspose_one,h])
      (orthogonal_compl_idem id) Y
  | succ l ih =>
    have z : R * (A^l * Y - R*Y) = 0 := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,rp,← Matrix.mul_assoc,id,sub_self]
    have b := (bound _ z).trans (mul_le_mul_of_nonneg_left ih hc.le)
    rwa [Matrix.mul_sub,← Matrix.mul_assoc,← pow_succ',← Matrix.mul_assoc,ar,
      ← mul_assoc,← pow_succ'] at b

theorem meet_decay_for (h : Pᴴ=P) (id : P*P=P) (k : Qᴴ=Q) (ie : Q*Q=Q)
    (eq : ∀ X, R*X=X ↔ P*X=X ∧ Q*X=X) (m : Rᴴ=R) (ir : R*R=R) :
    ∃ c ∈ Ioo (0:ℝ) 1, MeetDecay P Q R c := by
  obtain ⟨pr,qr⟩ := (eq R).mp ir
  have rp : R*P=R := by
    simpa only [conjTranspose_mul,h,m] using congrArg Matrix.conjTranspose pr
  have rq : R*Q=R := by
    simpa only [conjTranspose_mul,k,m] using congrArg Matrix.conjTranspose qr
  obtain ⟨a,ha,atop⟩ := meet_strict_uniform h id k ie eq
  obtain ⟨b,hb,btop⟩ := meet_strict_uniform k ie h id (R := R) (fun X => (eq X).trans and_comm)
  have hc : max a b ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.1.trans_le (le_max_left _ _),max_lt ha.2 hb.2⟩
  refine ⟨max a b,hc,pr,qr,rp,rq,orthogonal_norm_le h id,orthogonal_norm_le k ie,
    orthogonal_norm_le m ir,?_,?_⟩
  · exact meet_iter_residual hc.1 m ir (by rw [Matrix.mul_assoc,qr,pr])
      (by rw [← Matrix.mul_assoc,rp,rq])
      fun Y hy => (atop Y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact meet_iter_residual hc.1 m ir (by rw [Matrix.mul_assoc,pr,qr])
      (by rw [← Matrix.mul_assoc,rq,rp])
      fun Y hy => (btop Y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem meet_decay {B C : Space d} (pb : B.PosSemidef) (pc : C.PosSemidef) :
    ∃ R : Space d, (∀ X, R*X=X ↔ supportProj B*X=X ∧ supportProj C*X=X) ∧
      Rᴴ=R ∧ R*R=R ∧ ∃ c ∈ Ioo (0:ℝ) 1, MeetDecay (supportProj B) (supportProj C) R c := by
  have h := (supportProj_isHermitian pb.isHermitian).eq
  have i := supportProj_idem pb.isHermitian
  have k := (supportProj_isHermitian pc.isHermitian).eq
  have j := supportProj_idem pc.isHermitian
  obtain ⟨R,eq,m,ir⟩ := meet_proj_exists h i k j
  exact ⟨R,eq,m,ir,meet_decay_for h i k j eq m ir⟩

end QuantumSpectral

#print axioms QuantumSpectral.meet_iter_residual
#print axioms QuantumSpectral.meet_decay_for
#print axioms QuantumSpectral.meet_decay
