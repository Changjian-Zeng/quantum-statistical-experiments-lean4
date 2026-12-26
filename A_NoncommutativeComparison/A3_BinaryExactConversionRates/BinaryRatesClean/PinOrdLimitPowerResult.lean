import PinOrdLimitPowerBounds

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real RegularBridge
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {H β s : ℝ} {n : ℕ}
    {P Q E : Sq I}

omit [DecidableEq I] in
theorem sandwich_order {A B : Sq I} (q : Projector Q) (h : A ≤ B) :
    Q * A * Q ≤ Q * B * Q := by
  have a := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same Q
  rw [q.hermitian.eq,Matrix.mul_sub,Matrix.sub_mul] at a
  exact Matrix.le_iff.mpr a

theorem sandwich_square {R : Sq I} (q : Projector Q) (c : Commute R Q) :
    Q*R*(Q*R) = Q*(R*R)*Q := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc R Q,c.eq,Matrix.mul_assoc Q R,
    ← Matrix.mul_assoc Q Q,q.square,Matrix.mul_assoc Q (R*R),
    (c.mul_left c).eq,← Matrix.mul_assoc Q Q,q.square]

theorem power_window (hp : P.PosDef)
    (w : Window P E (exp ((-H-β/2)*n)) (exp ((-H+β/2)*n)))
    (q : Projector Q) (c : Commute Q P) (h : Q*P*Q ≤ exp ((-H+β)*n) • (1:Sq I))
    (hs : 0 < s) (hu : s < 1/4) (hb : 0 < β) :
    ∃ G : Sq I, PowerWindow P Q E (scaledPower P H s n) G H β s n := by
  let F := scaledPower P H s n
  let D := scaledPower P H (-s) n
  let R := D*E
  let G := Q*R
  obtain ⟨rp,rp2,b,d,a⟩ := power_reverse hp w hs hu hb
  have pe := w.center P (.refl _)
  have qe := w.center Q c
  have fp : Commute F P := power_commute hp H s n (.refl _)
  have fq : Commute F Q := power_commute hp H s n c.symm
  have fe : Commute F E := power_commute hp H s n pe
  have rq : Commute R Q := (power_commute hp H (-s) n c.symm).mul_left qe.symm
  have re : Commute R E := (power_commute hp H (-s) n pe).mul_left (.refl _)
  have rm : Commute R P := (power_commute hp H (-s) n (.refl _)).mul_left pe.symm
  have rf : Commute R F := (power_commute hp H (-s) n fp.symm).mul_left fe.symm
  have fg : F*G = Q*E := by
    unfold G R
    rw [← Matrix.mul_assoc,fq.eq,Matrix.mul_assoc,← Matrix.mul_assoc F D,
      show F*D=1 from power_unit hp H s n,Matrix.one_mul]
  have gf : Commute G F := fq.symm.mul_left rf
  have z := q.product w.toProjector qe
  have recov : F*(G*G)*F = Q*E := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (F*G),gf.eq,fg,z.square]
  have rest : F*(P*(G*G))*F = P*(Q*E) := by
    rw [← Matrix.mul_assoc,fp.eq,Matrix.mul_assoc P F,Matrix.mul_assoc P,recov]
  have gp : G.PosSemidef := by
    have k := rp.mul_mul_conjTranspose_same Q
    rw [q.hermitian.eq,Matrix.mul_assoc,rq.eq,← Matrix.mul_assoc,q.square] at k
    exact k
  have gg : G*G = Q*(R*R)*Q := sandwich_square q rq
  have pp : P*(G*G) = Q*(P*(R*R))*Q := by
    rw [gg,← Matrix.mul_assoc,← Matrix.mul_assoc,c.symm.eq,Matrix.mul_assoc Q P]
  have pgg : (P*(G*G)).PosSemidef := by
    rw [pp]
    simpa only [q.hermitian.eq] using rp2.mul_mul_conjTranspose_same Q
  have ig := power_inverse hp c
  refine ⟨G,gp,qe.mul_left re,c.mul_left rm,gf,(Commute.refl _).mul_left rq,fg,
    power_pos hp _ _ _,fp,fq,fe,ig,?_,pgg,?_,?_,?_,power_cap hp q c h hs hu hb,
    power_expand hp H s n,recov,rest⟩
  · simpa only [gp.isHermitian.eq] using posSemidef_self_mul_conjTranspose G
  · have k := sandwich_order q b
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,q.square] at k
    rw [gg]
    exact k
  · have k := sandwich_order q d
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,q.square] at k
    rw [pp]
    exact k
  · have k := sandwich_order q a
    rw [Matrix.mul_smul,Matrix.smul_mul,ig.eq,Matrix.mul_assoc P⁻¹,q.square] at k
    rw [gg]
    exact k

end PinOrd
#print axioms PinOrd.sandwich_order
#print axioms PinOrd.sandwich_square
#print axioms PinOrd.power_window
