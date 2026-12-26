import PeakConclusion

noncomputable section
namespace RayForms
open Matrix QuantumCommon QCert BlockDiagMemory CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

def binaryCols (D : Type) [Fintype D] [DecidableEq D] (m n : ℕ) :=
  symColumn D m ⊗ₖ symColumn D n

def sumCols (D : Type) [Fintype D] [DecidableEq D] (m n : ℕ) :=
  (symColumn D (m+n)).submatrix (splitWord D m n).symm id

def binarySplit (D : Type) [Fintype D] [DecidableEq D] (m n : ℕ) :
    Matrix (↥(typeSet D m) × ↥(typeSet D n)) (↥(typeSet D (m+n))) ℂ :=
  (binaryCols D m n)ᴴ * sumCols D m n

omit [Fintype D] in
theorem binary_counts (x : (Fin m → D) × (Fin n → D)) (d : D) :
    wordType ((splitWord D m n).symm x) d = wordType x.1 d + wordType x.2 d := by
  have e {k : ℕ} (w : Fin k → D) : wordType w d = ∑ i, if w i = d then (1:ℕ) else 0 := by
    simp [wordType]
  rw [e,e,e,Fin.sum_univ_add]
  let y := splitWord D m n ((splitWord D m n).symm x)
  change (∑ i, if y.1 i = d then (1:ℕ) else 0) + (∑ i, if y.2 i = d then (1:ℕ) else 0) = _
  rw [show y = x from Equiv.apply_symm_apply _ x]

theorem binary_rows (x : (Fin m → D) × (Fin n → D)) :
    (∑ y, (binaryCols D m n * (binaryCols D m n)ᴴ) x y) = 1 := by
  rw [binaryCols,conjTranspose_kronecker,← mul_kronecker_mul,Fintype.sum_prod_type]
  change (∑ a, ∑ b, (symColumn D m * (symColumn D m)ᴴ) x.1 a *
    (symColumn D n * (symColumn D n)ᴴ) x.2 b) = 1
  simp only [← Finset.mul_sum,sym_row_sum,mul_one]

theorem binary_support (x y : (Fin m → D) × (Fin n → D))
    (h : (binaryCols D m n * (binaryCols D m n)ᴴ) x y ≠ 0) :
    wordType ((splitWord D m n).symm x) = wordType ((splitWord D m n).symm y) := by
  rw [binaryCols,conjTranspose_kronecker,← mul_kronecker_mul,kronecker_apply] at h
  funext d
  rw [binary_counts,binary_counts,sym_support x.1 y.1 (left_ne_zero_of_mul h),
    sym_support x.2 y.2 (right_ne_zero_of_mul h)]

theorem binary_range (D : Type) [Fintype D] [DecidableEq D] (m n : ℕ) :
    binaryCols D m n * binarySplit D m n = sumCols D m n := by
  rw [binarySplit,← Matrix.mul_assoc]
  ext x i : 1
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y, (binaryCols D m n * (binaryCols D m n)ᴴ) x y * sumCols D m n x i := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (binaryCols D m n * (binaryCols D m n)ᴴ) x y = 0
      · rw [h,zero_mul,zero_mul]
      exact congrArg (_ * ·) (sym_eq (binary_support x y h).symm i)
    _ = _ := by rw [← Finset.sum_mul,binary_rows,one_mul]

theorem binary_action (A : Sq D) (m n : ℕ) :
    (binarySplit D m n)ᴴ * (symAct A m ⊗ₖ symAct A n) * binarySplit D m n =
      symAct A (m+n) := by
  have h : (binaryCols D m n)ᴴ * (tensorPowerMat A m ⊗ₖ tensorPowerMat A n) *
      binaryCols D m n = symAct A m ⊗ₖ symAct A n := by
    rw [binaryCols,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      symAct_tensor,symAct_tensor]
  rw [← h,Matrix.mul_assoc,Matrix.mul_assoc ((binaryCols D m n)ᴴ * _),binary_range,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,binary_range,
    sumCols,transfer_sandwich,← tensor_split,symAct_tensor]

theorem binary_iso (D : Type) [Fintype D] [DecidableEq D] (m n : ℕ) :
    (binarySplit D m n)ᴴ * binarySplit D m n = 1 := by
  simpa only [symAct_one,one_kronecker_one,Matrix.mul_one] using
    binary_action (1 : Sq D) m n

theorem binary_order {A : Sq D} (ha : A.PosDef) (m n : ℕ) :
    binarySplit D m n * symAct A (m+n) * (binarySplit D m n)ᴴ ≤
      symAct A m ⊗ₖ symAct A n := by
  refine compression_le (symAct_posDef ha (m+n)).posSemidef
    ((symAct_posDef ha m).posSemidef.kronecker (symAct_posDef ha n).posSemidef)
    (binary_iso D m n) (binary_action A m n) ?_
  rw [← mul_kronecker_mul,symAct_mul,symAct_mul,symAct_mul,binary_action]

end RayForms
#print axioms RayForms.binaryCols
#print axioms RayForms.sumCols
#print axioms RayForms.binarySplit
#print axioms RayForms.binary_counts
#print axioms RayForms.binary_rows
#print axioms RayForms.binary_support
#print axioms RayForms.binary_range
#print axioms RayForms.binary_action
#print axioms RayForms.binary_iso
#print axioms RayForms.binary_order