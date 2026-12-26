import WeakWide

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000
variable {G : Type} [Fintype G] [DecidableEq G] {A B U : Sq G} {ε : ℝ} {x : G → ℝ}

theorem trace_abs_diag (h : A.IsHermitian) (l : Uᴴ * U = 1)
    (e : A = U * realDiag x * Uᴴ) :
    (CFC.sqrt (Aᴴ*A)).trace.re = ∑ i, |x i| := by
  let y := fun i => |x i|
  have dp : (realDiag y).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨abs_nonneg _,rfl⟩
  have dd : realDiag x * realDiag x = realDiag y * realDiag y := by
    rw [realDiag,realDiag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by simp only [y,← sq,sq_abs])
  have s : Aᴴ*A = (U*realDiag y*Uᴴ)^2 := by
    rw [h.eq,e,sq,atAngle_rotate U l,atAngle_rotate U l,dd]
  rw [s,CFC.sqrt_sq _ (dp.mul_mul_conjTranspose_same U).nonneg,
    trace_mul_cycle,l,Matrix.one_mul,realDiag,trace_diagonal,← Complex.ofReal_sum,
    Complex.ofReal_re]

theorem trace_abs_lower (l : Uᴴ * U = 1) (r : U * Uᴴ = 1)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (e : A-B = U * realDiag x * Uᴴ) :
    (∑ i, |x i|) ≤ A.trace.re+B.trace.re := by
  have t (M : Sq G) : M.trace.re = ∑ i, ((Uᴴ*M*U) i i).re := by
    have w : (Uᴴ * M * U).trace = M.trace := by rw [trace_mul_cycle,r,Matrix.one_mul]
    rw [← w]
    simp only [Matrix.trace,diag,Complex.re_sum]
  have d : Uᴴ*A*U - Uᴴ*B*U = realDiag x := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub,e,← Matrix.mul_assoc,← Matrix.mul_assoc,l,
      Matrix.one_mul,Matrix.mul_assoc,l,Matrix.mul_one]
  rw [t A,t B,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a : 0 ≤ ((Uᴴ*A*U) i i).re :=
    (Complex.nonneg_iff.mp ((ha.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have b : 0 ≤ ((Uᴴ*B*U) i i).re :=
    (Complex.nonneg_iff.mp ((hb.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have w := congrArg (fun M : Sq G => (M i i).re) d
  simp only [Matrix.sub_apply,Complex.sub_re,realDiag,diagonal_apply_eq,Complex.ofReal_re] at w
  rw [abs_le]
  constructor <;> linarith

theorem traceNear_iff (ha : A.IsHermitian) (hb : B.IsHermitian) :
    traceNear A B ε ↔ (CFC.sqrt ((A-B)ᴴ * (A-B))).trace.re < ε := by
  have h := ha.sub hb
  let U : Sq G := h.eigenvectorUnitary
  let x := h.eigenvalues
  have e : A-B = U * realDiag x * Uᴴ := h.spectral_theorem
  have l : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have r : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  rw [trace_abs_diag h l e]
  constructor
  · rintro ⟨M,N,hm,hn,eq,lt⟩
    exact (trace_abs_lower l r hm hn (eq.symm.trans e)).trans_lt lt
  · intro lt
    let f := fun i => max (x i) 0
    let g := fun i => max (-x i) 0
    have p : (realDiag f).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩
    have q : (realDiag g).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩
    refine ⟨_,_,p.mul_mul_conjTranspose_same U,q.mul_mul_conjTranspose_same U,?_,?_⟩
    · have d : realDiag f - realDiag g = realDiag x := by
        rw [realDiag,realDiag,realDiag,diagonal_sub]
        apply congrArg Matrix.diagonal
        funext i
        rw [← Complex.ofReal_sub]
        apply congrArg Complex.ofReal
        unfold f g
        rcases le_total (x i) 0 with b|b
        · rw [max_eq_right b,max_eq_left (neg_nonneg.mpr b),zero_sub,neg_neg]
        · rw [max_eq_left b,max_eq_right (neg_nonpos.mpr b),sub_zero]
      rw [← Matrix.sub_mul,← Matrix.mul_sub,d,e]
    · have s (i : G) : f i + g i = |x i| := by
        unfold f g
        rcases le_total (x i) 0 with b|b
        · rw [max_eq_right b,max_eq_left (neg_nonneg.mpr b),zero_add,abs_of_nonpos b]
        · rw [max_eq_left b,max_eq_right (neg_nonpos.mpr b),add_zero,abs_of_nonneg b]
      have w (z : G → ℝ) : (U * realDiag z * Uᴴ).trace.re = ∑ i, z i := by
        rw [trace_mul_cycle,l,Matrix.one_mul,realDiag,trace_diagonal,← Complex.ofReal_sum,
          Complex.ofReal_re]
      rw [w,w,← Finset.sum_add_distrib]
      simpa only [s] using lt

end ArcRates
#print axioms ArcRates.trace_abs_diag
#print axioms ArcRates.trace_abs_lower
#print axioms ArcRates.traceNear_iff
