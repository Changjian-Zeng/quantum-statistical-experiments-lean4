import LeastQuantum
import VariableWeights
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

def spectralFrame (U : Mat H) (a : H → ℝ) : Mat H :=
  U * diagonal (fun i => (a i : ℂ)) * Uᴴ

theorem frame_word (U : Mat H) (a : H → ℝ) (n : ℕ) :
    tensorPowerMat (spectralFrame U a) n = spectralFrame (tensorPowerMat U n) (prodLaw a n) := by
  have h := congrFun (words_eq (fun _ : Unit => a) n) ()
  unfold spectralFrame
  rw [tensorPowerMat_conjTranspose,← tensorPowerMat_mul,← tensorPowerMat_mul]
  rw [show tensorPowerMat (diagonal (fun i => (a i : ℂ))) n =
    diagonal (fun i => (prodLaw a n i : ℂ)) from h]

theorem frame_word_exp (h : A.PosDef) (n : ℕ) (s : ℝ) :
    tensorPowerMat (spectralPow h.isHermitian s) n =
      spectralFrame (tensorPowerMat h.isHermitian.eigenvectorUnitary.val n)
        (fun x => prodLaw h.isHermitian.eigenvalues n x ^ s) := by
  have e : prodLaw (fun i => h.isHermitian.eigenvalues i ^ s) n =
      fun x => prodLaw h.isHermitian.eigenvalues n x ^ s := by
    funext x
    rw [prodLaw,prodLaw,Real.finsetProd_rpow _ _ (fun i _ => (h.eigenvalues_pos _).le)]
  rw [← e,← frame_word]
  rfl

theorem frame_trace (U V : Mat H) (a b : H → ℝ) :
    (spectralFrame U a * spectralFrame V b).trace.re =
      ∑ i, ∑ j, (a i * b j) * ‖(Uᴴ*V) i j‖^2 := by
  let D := diagonal (fun i => (a i : ℂ))
  let E := diagonal (fun i => (b i : ℂ))
  let W := Uᴴ * V
  have t : (spectralFrame U a * spectralFrame V b).trace =
      (D*W*E*Wᴴ).trace := by
    unfold spectralFrame
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, trace_mul_comm U]
    unfold W D E
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [t,trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal,diagonal_mul,conjTranspose_apply,RCLike.star_def]
  change (↑(a i) * W i j * ↑(b j) * _).re = a i * b j * ‖W i j‖^2
  rw [mul_right_comm (a i : ℂ),mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re,Complex.normSq_eq_norm_sq]

def cellSum (U V : Mat H) (a b : H → ℝ) (g : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, g (a i) (b j) * ‖(Uᴴ*V) i j‖^2

theorem moment_cells (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    quantumMoment ha.isHermitian hb.isHermitian s =
      cellSum ha.isHermitian.eigenvectorUnitary.val hb.isHermitian.eigenvectorUnitary.val
        ha.isHermitian.eigenvalues hb.isHermitian.eigenvalues (fun x y => meanCell x y s) :=
  frame_trace _ _ (fun i => ha.isHermitian.eigenvalues i ^ s)
    (fun j => hb.isHermitian.eigenvalues j ^ (1-s))

def wordCells (ha : A.PosDef) (hb : B.PosDef) (n : ℕ) :=
  cellSum (tensorPowerMat ha.isHermitian.eigenvectorUnitary.val n)
    (tensorPowerMat hb.isHermitian.eigenvectorUnitary.val n)
    (prodLaw ha.isHermitian.eigenvalues n) (prodLaw hb.isHermitian.eigenvalues n)

theorem word_moment_cells (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) (n : ℕ) :
    quantumMoment ha.isHermitian hb.isHermitian s ^ n =
      wordCells ha hb n (fun x y => meanCell x y s) := by
  let X := spectralPow ha.isHermitian s
  let Y := spectralPow hb.isHermitian (1-s)
  have e : (X * Y).trace = ((X * Y).trace.re : ℂ) := by
    have p := (positive_trace_product (pow_positive_matrix ha s).posSemidef
      (pow_positive_matrix hb (1-s)).posSemidef).1
    exact Complex.ext rfl (Complex.nonneg_iff.mp p).2.symm
  have f : (tensorPowerMat X n * tensorPowerMat Y n).trace.re = (X*Y).trace.re^n := by
    rw [tensorPowerMat_mul,tensorPowerMat_trace,e,← Complex.ofReal_pow,Complex.ofReal_re,
      Complex.ofReal_re]
  change (X * Y).trace.re ^ n = _
  rw [← f]
  unfold X Y
  rw [frame_word_exp ha,frame_word_exp hb,frame_trace]
  rfl

end MultipleDecisions
