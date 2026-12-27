import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace StateMixtures
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] [DecidableEq I]

def action (W : L → Matrix J I ℂ) (D : Matrix I I ℂ) : Matrix J J ℂ :=
  ∑ l, W l * D * (W l)ᴴ

/-- The loss under compression is a sum of positive squares. -/
theorem projection_defect (W : L → Matrix J I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hp : P.IsHermitian) (pp : P * P = P) (hq : Q.IsHermitian) (qq : Q * Q = Q)
    (tp : ∑ l, (W l)ᴴ * W l = 1) (inv : ∀ l, Q * W l * P = W l * P) :
    ∑ l, (Q * W l - W l * P)ᴴ * (Q * W l - W l * P) =
      (∑ l, (W l)ᴴ * Q * W l) - P := by
  have h (l : L) : (Q * W l - W l * P)ᴴ * (Q * W l - W l * P) =
      (W l)ᴴ * Q * W l - ((W l)ᴴ * W l) * P -
        (P * ((W l)ᴴ * W l) - P * ((W l)ᴴ * W l) * P) := by
    have e : (W l)ᴴ * Q * (W l * P) = (W l)ᴴ * W l * P := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,inv,Matrix.mul_assoc]
    have f := congrArg Matrix.conjTranspose e
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hp.eq,hq.eq,Matrix.mul_assoc] at f
    have g : (W l)ᴴ * Q * (Q * W l) = (W l)ᴴ * Q * W l := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,qq,Matrix.mul_assoc]
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hp.eq,hq.eq,Matrix.sub_mul,
        Matrix.mul_sub,Matrix.mul_sub,g,e]
    simp only [Matrix.mul_assoc,f]
  simp_rw [h]
  simp only [Finset.sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,tp,
    Matrix.mul_one,Matrix.one_mul,pp,sub_self,sub_zero]

theorem projection_return (W : L → Matrix J I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    {D : Matrix I I ℂ} (hd : D.PosSemidef)
    (hp : P.IsHermitian) (pp : P * P = P) (hq : Q.IsHermitian) (qq : Q * Q = Q)
    (tp : ∑ l, (W l)ᴴ * W l = 1) (inv : ∀ l, Q * W l * P = W l * P)
    (mass : (Q * action W D).trace = (P * D).trace) :
    action W (P * D * P) = Q * action W D * Q := by
  let H := CFC.sqrt D
  have hh : H * Hᴴ = D := by
    have e : Hᴴ = H := (CFC.sqrt_nonneg D).posSemidef.isHermitian
    rw [e]
    exact CFC.sqrt_mul_sqrt_self D hd.nonneg
  let B := fun l => Q * W l - W l * P
  have eq : (∑ l, ((B l * H)ᴴ * (B l * H)).trace) = 0 := by
    have t (l : L) : ((B l * H)ᴴ * (B l * H)).trace = ((B l)ᴴ * B l * D).trace := by
      rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,
        Matrix.mul_assoc,Matrix.mul_assoc (B l) H,hh,Matrix.mul_assoc]
    simp_rw [t]
    rw [← trace_sum,← Matrix.sum_mul]
    unfold B
    rw [projection_defect W P Q hp pp hq qq tp inv,Matrix.sub_mul,trace_sub,← mass,
      sub_eq_zero,Matrix.sum_mul,trace_sum,action,Matrix.mul_sum,trace_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht (l : L) : Q * W l * H = W l * P * H := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (posSemidef_conjTranspose_mul_self (B i * H)).trace_nonneg)).mp eq l
      (Finset.mem_univ l)
    have v := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h
    unfold B at v
    rw [Matrix.sub_mul,sub_eq_zero] at v
    exact v
  rw [action,action,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have v := congrArg (fun A => A * Aᴴ) (ht l)
  simp only [conjTranspose_mul,hq.eq,hp.eq,Matrix.mul_assoc] at v
  rw [← hh]
  simp only [Matrix.mul_assoc]
  exact v.symm

/-- The input system projection can be the support projection of the row. -/
theorem product_return {K : Type} [Fintype K] [DecidableEq K] [DecidableEq J]
    (W : L → Matrix (J × K) (I × K) ℂ)
    (A P : Matrix I I ℂ) (B : Matrix J J ℂ) (C S : Matrix K K ℂ)
    (ha : A.PosSemidef) (ta : A.trace = 1) (tb : B.trace = 1)
    (hc : C.PosSemidef)
    (hp : P.IsHermitian) (pp : P * P = P) (pa : P * A = A)
    (hs : S.IsHermitian) (ss : S * S = S)
    (tp : ∑ l, (W l)ᴴ * W l = 1)
    (inv : ∀ l, ((1 : Matrix J J ℂ) ⊗ₖ S) * W l * (P ⊗ₖ S) = W l * (P ⊗ₖ S))
    (out : action W (A ⊗ₖ C) = B ⊗ₖ C) :
    action W (A ⊗ₖ (S * C * S)) = B ⊗ₖ (S * C * S) := by
  have ap : A * P = A := by
    simpa only [conjTranspose_mul,hp.eq,ha.isHermitian.eq] using congrArg Matrix.conjTranspose pa
  have aux := projection_return W (P ⊗ₖ S) ((1 : Matrix J J ℂ) ⊗ₖ S) (ha.kronecker hc)
    (by unfold Matrix.IsHermitian; rw [conjTranspose_kronecker,hp.eq,hs.eq])
    (by rw [← mul_kronecker_mul,pp,ss])
    (by unfold Matrix.IsHermitian; rw [conjTranspose_kronecker,conjTranspose_one,hs.eq])
    (by rw [← mul_kronecker_mul,Matrix.one_mul,ss]) tp inv
    (by rw [out,← mul_kronecker_mul,← mul_kronecker_mul,pa,Matrix.one_mul,
      trace_kronecker,trace_kronecker,ta,tb])
  rwa [out,← mul_kronecker_mul,← mul_kronecker_mul,pa,ap,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at aux

end StateMixtures
