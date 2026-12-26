import ReadCriterion

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CongruentForms PeakForms ExteriorPowers TraceStates
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {L : Type} {N : ∀ W : Packet L, Sq W.D}

def labelValue (N : ∀ W : Packet L, Sq W.D) (y : L → ℝ) : ℝ :=
  (N (scalarInput y) () ()).re

theorem label_eq (n : Compatible N) (y : L → ℝ) :
    N (scalarInput y) = labelValue N y • (1 : Sq Unit) := by
  change (show Sq Unit from N (scalarInput y)) = _
  ext i j : 1
  cases i
  cases j
  have h : star (N (scalarInput y) () ()) = N (scalarInput y) () () :=
    (n.pos (scalarInput y)).1.apply () ()
  have e := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at e
  rw [Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    linarith

theorem label_mul (n : Compatible N) (y z : L → ℝ) :
    labelValue N (fun i => y i + z i) = labelValue N y * labelValue N z := by
  let U : Matrix Unit (Unit × Unit) ℂ := Matrix.of fun _ _ => 1
  have iso : Uᴴ * U = 1 := by
    ext i j : 1
    obtain ⟨⟨⟩,⟨⟩⟩ := i
    obtain ⟨⟨⟩,⟨⟩⟩ := j
    simp [U,Matrix.mul_apply]
  have t : Links (scalarInput (fun i => y i + z i)) ((scalarInput y).prod (scalarInput z)) U := by
    intro i
    change U * ((Real.exp (y i) • (1 : Sq Unit)) ⊗ₖ (Real.exp (z i) • (1 : Sq Unit))) =
      (Real.exp (y i + z i) • (1 : Sq Unit)) * U
    rw [smul_kronecker,kronecker_smul,one_kronecker_one,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,Real.exp_add]
  have h := compatible_frame n t iso
  rw [compatible_product n,label_eq n y,label_eq n z,label_eq n (fun i => y i + z i)] at h
  change U * ((labelValue N y • (1 : Sq Unit)) ⊗ₖ (labelValue N z • (1 : Sq Unit))) =
    (labelValue N (fun i => y i + z i) • (1 : Sq Unit)) * U at h
  rw [smul_kronecker,kronecker_smul,one_kronecker_one,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_smul] at h
  have e := congrArg (fun A : Matrix Unit (Unit × Unit) ℂ => A () ((),())) h.symm
  simpa only [U,Matrix.smul_apply,Matrix.of_apply,Complex.smul_re,smul_eq_mul,
    Complex.one_re,mul_one] using congrArg Complex.re e

end CircleRead
#print axioms CircleRead.labelValue
#print axioms CircleRead.label_eq
#print axioms CircleRead.label_mul
