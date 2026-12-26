import ScaleLaw

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {J : Type} [Fintype J] {E F H : J → Type}

def piMat (A : ∀ j, Matrix (F j) (E j) ℂ) : Matrix (∀ j, F j) (∀ j, E j) ℂ :=
  Matrix.of fun x y => ∏ j, A j (x j) (y j)

theorem piMat_apply (A : ∀ j, Matrix (F j) (E j) ℂ) (x : ∀ j, F j) (y : ∀ j, E j) :
    piMat A x y = ∏ j, A j (x j) (y j) := rfl

theorem piMat_star (A : ∀ j, Matrix (F j) (E j) ℂ) :
    (piMat A)ᴴ = piMat (fun j => (A j)ᴴ) := by
  ext x y : 1
  simp only [piMat_apply,conjTranspose_apply,star_prod]

theorem piMat_smul (r : J → ℝ) (A : ∀ j, Matrix (F j) (E j) ℂ) :
    piMat (fun j => r j • A j) = (∏ j, r j) • piMat A := by
  ext x y : 1
  simp only [piMat_apply,Matrix.smul_apply,← Complex.coe_smul,smul_eq_mul,
    Finset.prod_mul_distrib,Complex.ofReal_prod]

variable [DecidableEq J]

omit [DecidableEq J] in
theorem piMat_one (E : J → Type) [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)] :
    piMat (fun j => (1:Sq (E j))) = 1 := by
  ext x y : 1
  rw [piMat_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [Matrix.one_apply_ne h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

theorem piMat_mul [∀ j, Fintype (E j)]
    (A : ∀ j, Matrix (F j) (E j) ℂ) (B : ∀ j, Matrix (E j) (H j) ℂ) :
    piMat A * piMat B = piMat (fun j => A j * B j) := by
  ext x y : 1
  simp only [Matrix.mul_apply,piMat_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := E) (fun j z => A j (x j) z * B j z (y j))).symm

end CongruentForms
#print axioms CongruentForms.piMat
#print axioms CongruentForms.piMat_apply
#print axioms CongruentForms.piMat_star
#print axioms CongruentForms.piMat_smul
#print axioms CongruentForms.piMat_one
#print axioms CongruentForms.piMat_mul
