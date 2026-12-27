import Coherence.Harmonic
import Coherence.Whitening
import Coherence.Restrict

namespace CatSepAnchor
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G] [Fintype T]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
lemma killGram {A : Sq I} {B : Matrix I J ℂ} (ha : A.PosSemidef)
    (eq : Bᴴ * A * B = 0) : A * B = 0 := by
  classical
  have g : CFC.sqrt A * B = 0 := conjTranspose_mul_self_eq_zero.mp (by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ,rootGram ha,eq])
  rw [← rootGram ha, Matrix.mul_assoc,g,Matrix.mul_zero]

variable {V : T → Matrix (J × G) (I × G) ℂ}
  {R : T → Matrix (I × G) (J × G) ℂ} {X P A : Sq I} {Y Q : Sq J} {H : Sq G}

omit [DecidableEq I] [DecidableEq J] in
lemma columnEq (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (eq : act V (X ⊗ₖ H) = Y ⊗ₖ H) :
    (∑ t, V t * (X ⊗ₖ H) * R t) = (Y * Q) ⊗ₖ H := by
  simp only [r,← Matrix.mul_assoc,← Matrix.sum_mul]
  change act V (X ⊗ₖ H) * _ = _
  rw [eq,← mul_kronecker_mul,Matrix.mul_one]

omit [DecidableEq I] [DecidableEq J] in
lemma bothEq (q : Q.IsHermitian) (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (eq : act V (X ⊗ₖ H) = Y ⊗ₖ H) :
    (∑ t, (R t)ᴴ * (X ⊗ₖ H) * R t) = (Q * Y * Q) ⊗ₖ H := by
  have adj (t : T) : (R t)ᴴ = (Q ⊗ₖ (1 : Sq G)) * V t := by
    rw [r,conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,q.eq,conjTranspose_conjTranspose]
  have e := congrArg (fun M => (Q ⊗ₖ (1 : Sq G)) * M) (columnEq r eq)
  rw [← mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc] at e
  simpa only [adj,Matrix.mul_sum,Matrix.mul_assoc] using e

omit [DecidableEq J] in
lemma anchorKill (hp : KernelProj X P) (hq : KernelProj Y Q)
    (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (hx : X.PosSemidef) (hh : H.PosDef) (eq : act V (X ⊗ₖ H) = Y ⊗ₖ H) :
    ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t := by
  have e := bothEq hq.1 r eq
  rw [Matrix.mul_assoc,hq.2.1,Matrix.mul_zero,zero_kronecker] at e
  intro t
  have ha : (X ⊗ₖ H).PosSemidef := hx.kronecker hh.posSemidef
  have z := killGram ha (splitZero (fun j => ha.conjTranspose_mul_mul_same (R j)) e t)
  apply kernelLift hp
  have u := congrArg (fun M => ((1 : Sq I) ⊗ₖ H⁻¹) * M) z
  rwa [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,
    nonsing_inv_mul H ((isUnit_iff_isUnit_det H).mp hh.isUnit),Matrix.mul_zero] at u

omit [DecidableEq I] [DecidableEq J] [Fintype T] [Fintype J] in
lemma insertP (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t) (X : Sq I) (H : Sq G) (t : T) :
    ((X * P) ⊗ₖ H) * R t = (X ⊗ₖ H) * R t := by
  calc
    _ = (X ⊗ₖ H) * ((P ⊗ₖ (1 : Sq G)) * R t) := by
      rw [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one]
    _ = _ := by rw [pr]

omit [DecidableEq I] [DecidableEq J] in
lemma compressEq (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (r : ∀ t, R t = (V t)ᴴ * (Q ⊗ₖ (1 : Sq G)))
    (pr : ∀ t, (P ⊗ₖ (1 : Sq G)) * R t = R t) (eq : act V (X ⊗ₖ H) = Y ⊗ₖ H) :
    (∑ t, (R t)ᴴ * ((P * X * P) ⊗ₖ H) * R t) = (Q * Y * Q) ⊗ₖ H := by
  rw [← bothEq hq r eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  have adj := congrArg Matrix.conjTranspose (pr t)
  rw [conjTranspose_mul,conjTranspose_kronecker,hp.eq,conjTranspose_one] at adj
  rw [Matrix.mul_assoc,insertP pr,← Matrix.mul_assoc]
  conv_rhs => lhs; lhs; rw [← adj]
  rw [Matrix.mul_assoc (R t)ᴴ (P ⊗ₖ (1 : Sq G)),← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq J] [Fintype J] in
lemma sandwich (pa : A.PosSemidef) (H : Sq G) (B : Matrix (I × G) (J × G) ℂ) :
    (((CFC.sqrt A ⊗ₖ (1 : Sq G)) * B)ᴴ * ((1 : Sq I) ⊗ₖ H) *
      ((CFC.sqrt A ⊗ₖ (1 : Sq G)) * B)) = Bᴴ * (A ⊗ₖ H) * B := by
  rw [conjTranspose_mul, conjTranspose_kronecker,conjTranspose_one, ← Matrix.mul_assoc,
    Matrix.mul_assoc Bᴴ, Matrix.mul_assoc Bᴴ,
    ← mul_kronecker_mul,← mul_kronecker_mul, Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,
    rootGram pa]

omit [DecidableEq J] [Fintype J] in
lemma columnKill (hp : P.IsHermitian) (hx : X.PosSemidef) {p : ℝ}
    (grp : P * X * P = p • A) (Z : Matrix (I × G) (J × G) ℂ)
    (pa : A.PosSemidef) (h : (CFC.sqrt A ⊗ₖ (1 : Sq G)) * Z = 0) :
    ((X * P) ⊗ₖ (1 : Sq G)) * Z = 0 := by
  have g := congrArg (fun M => ((CFC.sqrt A)ᴴ ⊗ₖ (1 : Sq G)) * M) h
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul,rootGram pa,Matrix.one_mul,Matrix.mul_zero] at g
  have t : (X ⊗ₖ (1 : Sq G)) * ((P ⊗ₖ (1 : Sq G)) * Z) = 0 := by
    apply killGram (hx.kronecker PosSemidef.one)
    rw [conjTranspose_mul,conjTranspose_kronecker,hp.eq,conjTranspose_one,← Matrix.mul_assoc,
      Matrix.mul_assoc Zᴴ,Matrix.mul_assoc Zᴴ,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      grp,smul_kronecker,Matrix.mul_assoc,Matrix.smul_mul,g,smul_zero,Matrix.mul_zero]
  rwa [← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul] at t

omit [DecidableEq J] [Fintype J] in
lemma commuteRoot (A : Sq I) (H : Sq G) (B : Matrix (I × G) (J × G) ℂ) :
    ((1 : Sq I) ⊗ₖ H) * ((A ⊗ₖ (1 : Sq G)) * B) =
    (A ⊗ₖ (1 : Sq G)) * (((1 : Sq I) ⊗ₖ H) * B) := by
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma collapse {B : Matrix (I × G) (J × G) ℂ} {ρ D : Sq G}
    (hp : P.IsHermitian) (hx : X.PosSemidef) {p : ℝ}
    (grp : P * X * P = p • A) (pa : A.PosSemidef)
    (comm : ((1 : Sq I) ⊗ₖ H) * ((CFC.sqrt A ⊗ₖ (1 : Sq G)) * B) * ((1 : Sq J) ⊗ₖ ρ) =
      ((CFC.sqrt A ⊗ₖ (1 : Sq G)) * B) * ((1 : Sq J) ⊗ₖ H) * ((1 : Sq J) ⊗ₖ ρ))
    (hd : H * ρ * D = ρ) :
    ((X * P) ⊗ₖ H) * B * ((1 : Sq J) ⊗ₖ (ρ * D)) =
    ((X * P) ⊗ₖ (1 : Sq G)) * B * ((1 : Sq J) ⊗ₖ ρ) := by
  rw [commuteRoot] at comm
  let U := ((1 : Sq I) ⊗ₖ H) * B * ((1 : Sq J) ⊗ₖ ρ)
  let F := B * ((1 : Sq J) ⊗ₖ H) * ((1 : Sq J) ⊗ₖ ρ)
  have e : (CFC.sqrt A ⊗ₖ (1 : Sq G)) * (U - F) = 0 := by
    rw [Matrix.mul_sub,sub_eq_zero]
    simpa only [U,F,Matrix.mul_assoc] using comm
  have z := columnKill hp hx grp _ pa e
  rw [Matrix.mul_sub,sub_eq_zero] at z
  have u := congrArg (fun M => M * ((1 : Sq J) ⊗ₖ D)) z
  unfold U F at u
  simp only [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,hd] at u
  rw [Matrix.mul_assoc]
  conv_lhs => lhs; rw [← Matrix.mul_one (X * P), ← Matrix.one_mul H, mul_kronecker_mul]
  simpa only [Matrix.mul_assoc] using u

end CatSepAnchor
