import ArcResult

noncomputable section
namespace ArcOrder
open Matrix CongruentForms JointGrid QCert
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {M N : Sq D} {P Q : Sq E}

theorem pair_contraction {J : Matrix E D ℂ} (m : M.PosDef) (p : P.PosDef)
    (a : J * M * Jᴴ ≤ P) : ‖(CFC.sqrt P)⁻¹ * J * CFC.sqrt M‖ ≤ 1 := by
  let A := (CFC.sqrt P)⁻¹
  let U := A * J * CFC.sqrt M
  have ah : Aᴴ = A := (form_sqrt_pos p).inv.1.eq
  have ai : A * CFC.sqrt P = 1 := mul_eq_one_comm.mp (form_root_mul_inv p)
  have ip : A * P * Aᴴ = 1 := by
    calc
      A * P * Aᴴ = A * (CFC.sqrt P * CFC.sqrt P) * A := by
        rw [CFC.sqrt_mul_sqrt_self P p.posSemidef.nonneg, ah]
      _ = 1 := by rw [← Matrix.mul_assoc, ai, Matrix.one_mul, mul_eq_one_comm.mp ai]
  have eq : U * Uᴴ = A * (J * M * Jᴴ) * Aᴴ := by
    unfold U
    rw [conjTranspose_mul, form_root_self, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (CFC.sqrt M) (CFC.sqrt M), CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have bound : U * Uᴴ ≤ 1 := by
    rw [eq, ← ip]
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using
      (Matrix.le_iff.mp a).mul_mul_conjTranspose_same A
  have ne := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Matrix.posSemidef_self_mul_conjTranspose U).nonneg).mpr bound
  have sq := Matrix.l2_opNorm_conjTranspose_mul_self Uᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at sq
  rw [sq] at ne
  change ‖U‖ ≤ 1
  nlinarith [sq_nonneg (‖U‖ - 1)]

theorem pair_term {J : Matrix E D ℂ} (m : M.PosDef) (n : N.PosDef)
    (p : P.PosDef) (q : Q.PosDef) (a : J * M * Jᴴ ≤ P) (b : J * N * Jᴴ ≤ Q) :
    ‖CFC.sqrt M * (Jᴴ * J) * CFC.sqrt N‖ ≤ ‖CFC.sqrt P * CFC.sqrt Q‖ := by
  let U := (CFC.sqrt P)⁻¹ * J * CFC.sqrt M
  let V := (CFC.sqrt Q)⁻¹ * J * CFC.sqrt N
  let H := CFC.sqrt P * CFC.sqrt Q
  have l : CFC.sqrt P * U = J * CFC.sqrt M := by
    unfold U
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, form_root_mul_inv p, Matrix.one_mul]
  have r : CFC.sqrt Q * V = J * CFC.sqrt N := by
    unfold V
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, form_root_mul_inv q, Matrix.one_mul]
  have e : CFC.sqrt M * (Jᴴ * J) * CFC.sqrt N = Uᴴ * H * V := by
    calc
      _ = (J * CFC.sqrt M)ᴴ * (J * CFC.sqrt N) := by
        simp only [conjTranspose_mul, form_root_self, Matrix.mul_assoc]
      _ = Uᴴ * H * V := by
        rw [← l, ← r]
        simp only [conjTranspose_mul, form_root_self, H, Matrix.mul_assoc]
  rw [e]
  calc
    _ ≤ ‖Uᴴ * H‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Uᴴ * H‖ * 1 := mul_le_mul_of_nonneg_left (pair_contraction n q b) (norm_nonneg _)
    _ ≤ ‖U‖ * ‖H‖ := by rw [mul_one, ← Matrix.l2_opNorm_conjTranspose U]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right (pair_contraction m p a) (norm_nonneg _)
    _ = _ := one_mul _

theorem pair_bound {K : Type*} [Fintype K] (m : M.PosDef) (n : N.PosDef)
    (p : P.PosDef) (q : Q.PosDef) (J : K → Matrix E D ℂ)
    (e : ∑ k, (J k)ᴴ * J k = 1)
    (a : ∀ k, J k * M * (J k)ᴴ ≤ P) (b : ∀ k, J k * N * (J k)ᴴ ≤ Q) :
    ‖CFC.sqrt M * CFC.sqrt N‖ ≤ (Fintype.card K : ℝ) * ‖CFC.sqrt P * CFC.sqrt Q‖ := by
  have s : CFC.sqrt M * CFC.sqrt N =
      ∑ k, CFC.sqrt M * ((J k)ᴴ * J k) * CFC.sqrt N := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, e, Matrix.mul_one]
  rw [s]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun k _ => pair_term m n p q (a k) (b k))).trans_eq (by simp)

end ArcOrder
#print axioms ArcOrder.pair_contraction
#print axioms ArcOrder.pair_term
#print axioms ArcOrder.pair_bound
