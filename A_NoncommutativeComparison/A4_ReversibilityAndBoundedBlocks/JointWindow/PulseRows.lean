import KrausRow
import PhaseField

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {d b n m h : ℕ} {X : Fin h → Space d} {A : Fin h → Space b}

def pulseRow (P Q : Space d) (s : ℝ) :=
  phaseField P 1 * exp (s • direction P Q) * (phaseField P 1)ᴴ

theorem phaseGram {P : Space d} (hp : P.PosDef) :
    phaseField P 1 * (phaseField P 1)ᴴ = P := by
  have h : (cfc Real.log P).IsHermitian := cfc_predicate Real.log _
  rw [phaseField, one_smul, (h.smul (star_trivial (1/2:ℝ))).exp.eq,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
    show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul]
  exact CFC.exp_log _ hp.isStrictlyPositive

theorem pulseRow_one {P Q : Space d} (hp : P.PosDef) (hq : Q.PosDef) :
    pulseRow P Q 1 = Q := by
  let U := cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) P
  have hu : IsStrictlyPositive U := by
    rw [show U = CFC.rpow P (-(1:ℝ)/2) from
      (CFC.rpow_eq_cfc_real hp.isStrictlyPositive.nonneg).symm]
    exact IsStrictlyPositive.rpow _ _ hp.isStrictlyPositive
  have hs : Uᴴ = U := hu.isSelfAdjoint
  have ht := hq.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu.isUnit)
  rw [hs] at ht
  have he : exp (direction P Q) = U * Q * U := CFC.exp_log _ ht.isStrictlyPositive
  have hi : phaseField P 1 * U = 1 := by
    change phaseField P 1 * cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) P = 1
    rw [← scaled_log_exp hp.isStrictlyPositive, phaseField, one_smul]
    change exp ((1/2:ℝ) • CFC.log P) * exp ((-(1:ℝ)/2) • CFC.log P) = 1
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul, show (1/2:ℝ) + -1/2 = 0 by norm_num, zero_smul, exp_zero]
  have hi' := congrArg Matrix.conjTranspose hi
  rw [conjTranspose_mul, hs, conjTranspose_one] at hi'
  rw [pulseRow, one_smul, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi,
    Matrix.one_mul, Matrix.mul_assoc, hi', Matrix.mul_one]

theorem pulseGenerator_adjoint {D : Space d} {T : Space b}
    (hd : D.IsHermitian) (ht : T.IsHermitian) (n : ℕ) :
    (jointGenerator n D T).IsHermitian := by
  have h : (tensorMatrix n D)ᴴ = tensorMatrix n D := by
    simp only [tensor_expand,conjTranspose_sum,← tensor_site_star,hd.eq]
  rw [IsHermitian,jointGenerator,factorSum,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_kronecker,h,ht.eq,conjTranspose_one,conjTranspose_one]

theorem pulseGenerator_exp (D : Space d) (T : Space b) (n : ℕ) (s : ℝ) :
    exp (s • jointGenerator n D T) = jointState n (exp (s • D)) (exp (s • T)) := by
  have h : tensorMatrix n (s • D) = s • tensorMatrix n D :=
    ((tensorMatrix n).restrictScalars ℝ).map_smul s D
  have e : s • jointGenerator n D T = jointGenerator n (s • D) (s • T) := by
    rw [jointGenerator,jointGenerator,factorSum,factorSum,h,smul_kronecker,
      kronecker_smul,smul_add]
  rw [e,jointGenerator,exponential_factorSum,tensor_exp,jointState]

theorem pulseJoint_gram (P Q : Space d) (C E : Space b) (n : ℕ) (s : ℝ) :
    let J := jointState n (phaseField P 1) (phaseField C 1)
    J * exp (s • jointGenerator n (direction P Q) (direction C E)) * Jᴴ =
      jointState n (pulseRow P Q s) (pulseRow C E s) := by
  dsimp only
  rw [pulseGenerator_exp]
  simp only [pulseRow, jointState, conjTranspose_kronecker, tensorPowerMat_conjTranspose,
    ← mul_kronecker_mul, tensorPowerMat_mul]

theorem pulseJoint_unit (P : Space d) (C : Space b) (n : ℕ) :
    IsUnit (jointState n (phaseField P 1) (phaseField C 1)) := by
  rw [phaseField,phaseField,one_smul,one_smul,← pulseGenerator_exp (cfc Real.log P) (cfc Real.log C) n (1/2)]
  exact Matrix.isUnit_exp _

theorem pulseJoint_base {P : Space d} {C : Space b} (hp : P.PosDef) (hc : C.PosDef) (n : ℕ) :
    let J := jointState n (phaseField P 1) (phaseField C 1)
    J * Jᴴ = jointState n P C := by
  dsimp only
  simp only [jointState, conjTranspose_kronecker, tensorPowerMat_conjTranspose,
    ← mul_kronecker_mul, tensorPowerMat_mul, phaseGram hp, phaseGram hc]

theorem pulseJoint_end {P Q : Space d} {C E : Space b}
    (hp : P.PosDef) (hq : Q.PosDef) (hc : C.PosDef) (he : E.PosDef) (n : ℕ) :
    let J := jointState n (phaseField P 1) (phaseField C 1)
    J * exp (jointGenerator n (direction P Q) (direction C E)) * Jᴴ =
      jointState n Q E := by
  simpa only [one_smul, pulseRow_one hp hq, pulseRow_one hc he] using pulseJoint_gram P Q C E n 1

theorem pulseJoint_order (hx : ∀ i, (X i).PosDef) (ha : ∀ i, (A i).PosDef)
    (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (hΦ : ∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i)
    (a i : Fin h) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Φ.apply (jointState n (pulseRow (X a) (X i) s) (pulseRow (A a) (A i) s)) ≤
      jointState m (pulseRow (X a) (X i) s) (pulseRow (A a) (A i) s) := by
  have hd : (direction (X a) (X i)).IsHermitian := cfc_predicate Real.log _
  have ht : (direction (A a) (A i)).IsHermitian := cfc_predicate Real.log _
  rw [← pulseJoint_gram, ← pulseJoint_gram]
  refine kraus_row Φ (pulseGenerator_adjoint hd ht n) (pulseGenerator_adjoint hd ht m)
    (pulseJoint_unit _ _ _) ?_ ?_ hs
  · rw [pulseJoint_base (hx a) (ha a), pulseJoint_base (hx a) (ha a)]
    exact hΦ a
  · rw [pulseJoint_end (hx a) (hx i) (ha a) (ha i), pulseJoint_end (hx a) (hx i) (ha a) (ha i)]
    exact hΦ i

end LieMemory
