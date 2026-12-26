import WeakRoot

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {G : Type} [Fintype G] [DecidableEq G]
  {P Q A B Y Z σ : Sq G}

def aligned (P Q A B Y Z : Sq G) : Sq G :=
  (P+Q) + (A*Y - (P+Q)*B*Z) * Z

def leftPart (B Z : Sq G) : Sq G := B - (B*Z)*(B*Z)ᴴ

omit [DecidableEq G] in
theorem part_zero (hb : B.IsHermitian) (hq : Q.IsHermitian) (z : AxisInverse Q B Z) :
    Q * leftPart B Z = 0 := by
  have e : leftPart B Z * Q = 0 := by
    rw [leftPart,Matrix.sub_mul,conjTranspose_mul,hb.eq,z.herm.eq,
      Matrix.mul_assoc B Z,← Matrix.mul_assoc Z,Matrix.mul_assoc B,z.twice,sub_self]
  have h : (leftPart B Z).IsHermitian :=
    hb.sub (Matrix.posSemidef_self_mul_conjTranspose _).1
  simpa only [conjTranspose_mul,hq.eq,h.eq,conjTranspose_zero] using
    congrArg Matrix.conjTranspose e

omit [DecidableEq G] in
theorem aligned_center (u : (P+Q)*A = A) (Y : Sq G) : aligned P Q A A Y Y = P+Q := by
  rw [aligned,u,sub_self,Matrix.zero_mul,add_zero]

omit [DecidableEq G] in
theorem aligned_column (P : Sq G) (y : AxisInverse Q A Y) (z : AxisInverse Q B Z) :
    aligned P Q A B Y Z * (B*Z) = A*Y := by
  rw [aligned,Matrix.add_mul,Matrix.mul_assoc _ Z,← Matrix.mul_assoc Z,z.mid,
    Matrix.sub_mul,Matrix.mul_assoc _ Y,y.right,Matrix.mul_assoc _ Z,z.right,
    ← Matrix.mul_assoc,add_sub_cancel]

omit [DecidableEq G] in
theorem aligned_left (A Y : Sq G) (z : AxisInverse Q B Z) {T : Sq G} (t : Q*T = 0) :
    aligned P Q A B Y Z * T = P*T := by
  have e : Z*T = 0 := by
    rw [← z.right,Matrix.mul_assoc,t,Matrix.mul_zero]
  rw [aligned,Matrix.add_mul,Matrix.mul_assoc _ Z T,e,Matrix.mul_zero,add_zero,
    Matrix.add_mul,t,add_zero]

omit [DecidableEq G] in
theorem aligned_effect (P : Sq G) (hb : B.IsHermitian) (hq : Q.IsHermitian)
    (y : AxisInverse Q A Y) (z : AxisInverse Q B Z) :
    let K := aligned P Q A B Y Z
    K*B*Kᴴ = P*leftPart B Z*Pᴴ + (A*Y)*(A*Y)ᴴ := by
  intro K
  have k : K * leftPart B Z = P * leftPart B Z :=
    aligned_left A Y z (part_zero hb hq z)
  have h : (leftPart B Z).IsHermitian := hb.sub (Matrix.posSemidef_self_mul_conjTranspose _).1
  have k' := congrArg Matrix.conjTranspose k
  rw [conjTranspose_mul,conjTranspose_mul,h.eq] at k'
  have e : B = leftPart B Z + (B*Z)*(B*Z)ᴴ := (sub_add_cancel _ _).symm
  have c : K * (B*Z) = A*Y := aligned_column P y z
  calc
    K*B*Kᴴ = K*(leftPart B Z + (B*Z)*(B*Z)ᴴ)*Kᴴ := by conv_lhs => arg 1; rhs; rw [e]
    _ = _ := by
      rw [Matrix.mul_add,Matrix.add_mul,k,Matrix.mul_assoc P,k',← Matrix.mul_assoc P,
        ← Matrix.mul_assoc K,Matrix.mul_assoc (K*(B*Z)),← conjTranspose_mul,c]

omit [DecidableEq G] in
theorem aligned_difference (ha : A.IsHermitian) (hb : B.IsHermitian) (hq : Q.IsHermitian)
    (pp : P * P = P) (u : (P+Q)*A = A) (y : AxisInverse Q A Y) (z : AxisInverse Q B Z) :
    let K := aligned P Q A B Y Z
    P*(A-K*B*Kᴴ) = A-K*B*Kᴴ := by
  intro K
  have e : P * leftPart A Y = leftPart A Y := by
    have w : (P+Q)*leftPart A Y = leftPart A Y := by
      rw [leftPart,Matrix.mul_sub,u,← Matrix.mul_assoc,← Matrix.mul_assoc,u]
    rwa [Matrix.add_mul,part_zero ha hq y,add_zero] at w
  have a : A-K*B*Kᴴ = leftPart A Y - P*leftPart B Z*Pᴴ := by
    rw [show K = aligned P Q A B Y Z from rfl,aligned_effect P hb hq y z]
    unfold leftPart
    abel
  rw [a,Matrix.mul_sub,e,← Matrix.mul_assoc P,← Matrix.mul_assoc P,pp]

end ArcRates
#print axioms ArcRates.aligned
#print axioms ArcRates.leftPart
#print axioms ArcRates.part_zero
#print axioms ArcRates.aligned_center
#print axioms ArcRates.aligned_column
#print axioms ArcRates.aligned_left
#print axioms ArcRates.aligned_effect
#print axioms ArcRates.aligned_difference
