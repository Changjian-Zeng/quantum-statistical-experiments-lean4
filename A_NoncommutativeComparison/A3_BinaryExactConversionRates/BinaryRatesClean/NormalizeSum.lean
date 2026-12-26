import SingleTraceBound

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {M : Sq D} {N : Sq E}

theorem normalize_sum {K : Type*} [Fintype K] (m : M.PosDef) (n : N.PosDef)
    (J : K → Matrix E D ℂ) {c : ℝ} (e : M ≤ c • ∑ k, (J k)ᴴ * N * J k) :
    (1 : Sq D) ≤ c • ∑ k, (CFC.sqrt N * J k * (CFC.sqrt M)⁻¹)ᴴ *
      (CFC.sqrt N * J k * (CFC.sqrt M)⁻¹) := by
  let A := (CFC.sqrt M)⁻¹
  have ai : A * CFC.sqrt M = 1 := mul_eq_one_comm.mp (form_root_mul_inv m)
  have ah : Aᴴ = A := (form_sqrt_pos m).inv.1.eq
  have ip : Aᴴ * M * A = 1 := by
    calc
      _ = A * (CFC.sqrt M * CFC.sqrt M) * A := by
        rw [CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg, ah]
      _ = 1 := by rw [← Matrix.mul_assoc, ai, Matrix.one_mul, mul_eq_one_comm.mp ai]
  have t := (Matrix.le_iff.mp e).conjTranspose_mul_mul_same A
  rw [Matrix.mul_sub, Matrix.sub_mul, ip, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, ← Matrix.le_iff] at t
  apply t.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have r : (CFC.sqrt N * J k)ᴴ * (CFC.sqrt N * J k) = (J k)ᴴ * N * J k := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt N)ᴴ,
      form_root_gram n]
  rw [← r, conjTranspose_mul (CFC.sqrt N * J k) A]
  simp only [Matrix.mul_assoc, A]

theorem normalize_push {J : Matrix E D ℂ} {X : Sq D} {Y : Sq E} (m : M.PosDef)
    (a : J * X * Jᴴ ≤ Y) :
    (CFC.sqrt N * J * (CFC.sqrt M)⁻¹) * (CFC.sqrt M * X * CFC.sqrt M) *
      (CFC.sqrt N * J * (CFC.sqrt M)⁻¹)ᴴ ≤ CFC.sqrt N * Y * CFC.sqrt N := by
  let T := CFC.sqrt N * J * (CFC.sqrt M)⁻¹
  have l : T * CFC.sqrt M = CFC.sqrt N * J := by
    unfold T
    rw [Matrix.mul_assoc, mul_eq_one_comm.mp (form_root_mul_inv m), Matrix.mul_one]
  have r : CFC.sqrt M * Tᴴ = Jᴴ * CFC.sqrt N := by
    simpa only [conjTranspose_mul, form_root_self] using congrArg Matrix.conjTranspose l
  have b := (Matrix.le_iff.mp a).mul_mul_conjTranspose_same (CFC.sqrt N)
  rw [Matrix.mul_sub, Matrix.sub_mul, form_root_self, ← Matrix.le_iff] at b
  change T * (CFC.sqrt M * X * CFC.sqrt M) * Tᴴ ≤ _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (CFC.sqrt M), r]
  simpa only [Matrix.mul_assoc] using b

end ArcOrder
#print axioms ArcOrder.normalize_sum
#print axioms ArcOrder.normalize_push
