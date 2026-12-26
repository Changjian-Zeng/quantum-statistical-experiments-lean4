import SingleCompare

noncomputable section
namespace ArcOrder
open Matrix CongruentForms JointGrid QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {K : Type*} {M : Sq D} {N : Sq E}

def reverseKraus (M : Sq D) (N : Sq E) (J : K → Matrix E D ℂ) (k : K) : Matrix D E ℂ :=
  CFC.sqrt M * (J k)ᴴ * (CFC.sqrt N)⁻¹

theorem reverse_gram [Fintype K] (m : M.PosDef) (n : N.PosDef)
    (J : K → Matrix E D ℂ) (h : ∑ k, J k * M * (J k)ᴴ = N) :
    ∑ k, (reverseKraus M N J k)ᴴ * reverseKraus M N J k = 1 := by
  let A := (CFC.sqrt N)⁻¹
  have ai : A * CFC.sqrt N = 1 := mul_eq_one_comm.mp (form_root_mul_inv n)
  have c : Aᴴ * N * A = 1 := by
    calc
      _ = A * (CFC.sqrt N * CFC.sqrt N) * A := by
        rw [CFC.sqrt_mul_sqrt_self _ n.posSemidef.nonneg, (form_sqrt_pos n).inv.1.eq]
      _ = 1 := by rw [← Matrix.mul_assoc, ai, Matrix.one_mul, mul_eq_one_comm.mp ai]
  conv_rhs => rw [← c, ← h, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have z : (CFC.sqrt M * (J k)ᴴ)ᴴ * (CFC.sqrt M * (J k)ᴴ) = J k * M * (J k)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (CFC.sqrt M)ᴴ, form_root_gram m]
  rw [← z]
  change (CFC.sqrt M * (J k)ᴴ * A)ᴴ * (CFC.sqrt M * (J k)ᴴ * A) = _
  rw [conjTranspose_mul (CFC.sqrt M * (J k)ᴴ) A]
  simp only [Matrix.mul_assoc]

theorem reverse_row (_m : M.PosDef) (n : N.PosDef) (J : K → Matrix E D ℂ) (k : K)
    {X : Sq D} {Y : Sq E} (h : (J k)ᴴ * Y * J k ≤ X) :
    reverseKraus M N J k * (CFC.sqrt N * Y * CFC.sqrt N) * (reverseKraus M N J k)ᴴ ≤
      CFC.sqrt M * X * CFC.sqrt M := by
  exact normalize_push (N := M) (J := (J k)ᴴ) n (by rwa [conjTranspose_conjTranspose])

theorem reverse_base [Fintype K] (m : M.PosDef) (n : N.PosDef)
    (J : K → Matrix E D ℂ) (g : ∑ k, (J k)ᴴ * J k = 1) (k : K) :
    reverseKraus M N J k * N * (reverseKraus M N J k)ᴴ ≤ M := by
  have h : (J k)ᴴ * (1 : Sq E) * J k ≤ (1 : Sq D) := by
    rw [Matrix.mul_one, ← g]
    exact Finset.single_le_sum (f := fun j => (J j)ᴴ * J j)
      (fun j _ => (Matrix.posSemidef_conjTranspose_mul_self (J j)).nonneg) (Finset.mem_univ k)
  simpa only [Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self _ n.posSemidef.nonneg] using reverse_row m n J k h

end ArcOrder
#print axioms ArcOrder.reverseKraus
#print axioms ArcOrder.reverse_gram
#print axioms ArcOrder.reverse_row
#print axioms ArcOrder.reverse_base
