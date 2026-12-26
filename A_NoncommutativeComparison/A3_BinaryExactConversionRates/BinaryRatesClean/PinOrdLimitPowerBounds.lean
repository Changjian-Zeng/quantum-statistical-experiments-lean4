import PinOrdLimitPowerCore

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {H β s : ℝ} {n : ℕ}
    {P Q E : Sq I}

theorem scale_scalar {x : ℝ} (hx : 0 < x)
    (h : x ≤ exp ((-H+β)*n)) (hs : 0 ≤ s) (hu : s ≤ 1/4) (hb : 0 ≤ β) :
    exp ((H*n+log x)*s) * exp ((H*n+log x)*s) ≤ exp (β*n) := by
  have b := log_le_log hx h
  rw [log_exp] at b
  rw [← exp_add,exp_le_exp]
  have g : H*n+log x ≤ β*n := by linarith
  nlinarith [mul_le_mul_of_nonneg_right g hs,mul_le_mul_of_nonneg_left hu
    (mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n))]

theorem reverse_scalar {x : ℝ} (hx : 0 < x)
    (l : exp ((-H-β/2)*n) ≤ x) (u : x ≤ exp ((-H+β/2)*n))
    (hs : 0 ≤ s) (hu : s ≤ 1/4) (hb : 0 ≤ β) :
    let a := exp ((H*n+log x)*(-s))
    a*a ≤ exp (β*n) ∧ x*(a*a) ≤ exp ((-H+2*β)*n) ∧
      a*a ≤ exp ((-H+2*β)*n) * x⁻¹ := by
  intro a
  have b := log_le_log (exp_pos _) l
  rw [log_exp] at b
  have g : -(H*n+log x) ≤ β*n := by
    nlinarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n)]
  have p : a*a ≤ exp (β*n) := by
    unfold a
    rw [← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right g hs,mul_le_mul_of_nonneg_left hu
      (mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n))]
  have t : x*(a*a) ≤ exp ((-H+2*β)*n) := by
    refine (mul_le_mul u p (mul_self_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n)]
  exact ⟨p,t,by rw [← div_eq_mul_inv,le_div_iff₀ hx,mul_comm]; exact t⟩

theorem power_cap (hp : P.PosDef) (q : Projector Q) (c : Commute Q P)
    (h : Q*P*Q ≤ exp ((-H+β)*n) • (1:Sq I))
    (hs : 0 < s) (hu : s < 1/4) (hb : 0 < β) :
    scaledPower P H s n * Q * scaledPower P H s n ≤ exp (β*n) • Q := by
  obtain ⟨A,m,a,p,t,hm,_,e,f⟩ := joint_spectrum hp q.pos c.symm.eq
  rw [← e,← f] at h ⊢
  rw [← f] at q
  rw [WindowBridge.spectral_mul p,WindowBridge.spectral_mul p,diag_const p] at h
  rw [power_diag p hm,WindowBridge.spectral_mul p,WindowBridge.spectral_mul p,diag_smul]
  apply diag_compare p
  intro i
  have k := diag_order p t h i
  rcases diag_projector p t q i with z|z
  · simp [z]
  · simp only [z,one_mul,mul_one] at k ⊢
    exact scale_scalar (hm i) k hs.le hu.le hb.le

theorem power_reverse (hp : P.PosDef)
    (w : Window P E (exp ((-H-β/2)*n)) (exp ((-H+β/2)*n)))
    (hs : 0 < s) (hu : s < 1/4) (hb : 0 < β) :
    let R := scaledPower P H (-s) n * E
    R.PosSemidef ∧ (P*(R*R)).PosSemidef ∧
      R*R ≤ exp (β*n) • (1:Sq I) ∧ P*(R*R) ≤ exp ((-H+2*β)*n) • (1:Sq I) ∧
      R*R ≤ exp ((-H+2*β)*n) • P⁻¹ := by
  obtain ⟨A,m,a,p,t,hm,ha,e,f⟩ := joint_spectrum hp w.pos (w.center P (.refl _)).eq
  have q := w.toProjector
  have l := w.lower
  have u := w.upper
  rw [← e,← f,WindowBridge.spectral_mul p,diag_smul] at l u
  rw [← f] at q
  let v i := exp ((H*n+log (m i))*(-s))*a i
  have k (i : I) : v i*v i ≤ exp (β*n) ∧ m i*(v i*v i) ≤ exp ((-H+2*β)*n) ∧
      v i*v i ≤ exp ((-H+2*β)*n) * (m i)⁻¹ := by
    have b := diag_order p t l i
    have d := diag_order p t u i
    rcases diag_projector p t q i with z|z
    · simp only [v,z,mul_zero]
      exact ⟨(exp_pos _).le,(exp_pos _).le,mul_nonneg (exp_pos _).le (inv_nonneg.mpr (hm i).le)⟩
    · simp only [v,z,mul_one] at b d ⊢
      exact reverse_scalar (hm i) b d hs.le hu.le hb.le
  rw [← e,← f,power_diag p hm,WindowBridge.spectral_mul p,diag_inverse p hm]
  dsimp only
  rw [WindowBridge.spectral_mul p,WindowBridge.spectral_mul p,diag_const p,
    diag_const p,diag_smul]
  exact ⟨diag_positive p (fun i => mul_nonneg (exp_pos _).le (ha i)),
    diag_positive p (fun i => mul_nonneg (hm i).le (mul_self_nonneg _)),
    diag_compare p (fun i => (k i).1),diag_compare p (fun i => (k i).2.1),
    diag_compare p (fun i => (k i).2.2)⟩

end PinOrd
#print axioms PinOrd.scale_scalar
#print axioms PinOrd.reverse_scalar
#print axioms PinOrd.power_cap
#print axioms PinOrd.power_reverse
