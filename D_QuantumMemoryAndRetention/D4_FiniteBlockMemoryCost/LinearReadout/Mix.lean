import Diagonal
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert

variable {x y h : ℝ} {A B : Sq Bit}

theorem two_pos (hx : 0 < x) (hy : 0 < y) : (two x y).PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simp [hx, hy]

theorem two_trace (x y : ℝ) : (two x y).trace = (x:ℂ) + y := by
  simp [two,realDiag,Matrix.trace,Fin.sum_univ_two]

theorem turn_star (h : ℝ) : (turn h)ᴴ = turn h := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem turn_sq (hh : 0 ≤ h) (hu : h ≤ 1) : turn h * turn h = 1 := by
  have e : (Real.sqrt h : ℂ)^2 = (h:ℂ) := by exact_mod_cast Real.sq_sqrt hh
  have d : (Real.sqrt (1-h) : ℂ)^2 = 1-(h:ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu)
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [turn] <;>
    first | ring1 | linear_combination e + d

theorem turn_unit (hh : 0 ≤ h) (hu : h ≤ 1) : IsUnit (turn h) :=
  ⟨⟨turn h,turn h,turn_sq hh hu,turn_sq hh hu⟩,rfl⟩

def rot (h : ℝ) (M : Sq Bit) := turn h * M * (turn h)ᴴ

theorem rot_pos (hh : 0 ≤ h) (hu : h ≤ 1) (ha : A.PosDef) : (rot h A).PosDef := by
  rw [rot,← Matrix.star_eq_conjTranspose]
  exact (turn_unit hh hu).posDef_star_right_conjugate_iff.mpr ha

theorem rot_mul (hh : 0 ≤ h) (hu : h ≤ 1) (M N : Sq Bit) :
    rot h M * rot h N = rot h (M*N) := by
  unfold rot
  rw [turn_star,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (turn h) (turn h),
    turn_sq hh hu, Matrix.mul_one, Matrix.mul_assoc (turn h)]

theorem rot_rot (hh : 0 ≤ h) (hu : h ≤ 1) (M : Sq Bit) : rot h (rot h M) = M := by
  unfold rot
  rw [turn_star,← Matrix.mul_assoc,← Matrix.mul_assoc,turn_sq hh hu,Matrix.one_mul,
      Matrix.mul_assoc,turn_sq hh hu,Matrix.mul_one]

theorem rot_trace (hh : 0 ≤ h) (hu : h ≤ 1) (M : Sq Bit) :
    (rot h M).trace = M.trace := by
  rw [rot,turn_star,Matrix.trace_mul_comm,← Matrix.mul_assoc,turn_sq hh hu,
    Matrix.one_mul]

theorem rot_mpow (hh : 0 ≤ h) (hu : h ≤ 1) (ha : A.PosDef) (p : ℝ) :
    mpow (rot h A) p = rot h (mpow A p) := by
  let V : Sq Bit := ha.1.eigenvectorUnitary
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self ha.1.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := Unitary.coe_mul_star_self ha.1.eigenvectorUnitary
  have r (D : Sq Bit) : (turn h*V)*D*(turn h*V)ᴴ = rot h (V*D*Vᴴ) := by
    simp only [rot,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [mpow_of_diag (U := turn h * V) (rot_pos hh hu ha).1 p ha.1.eigenvalues,
      r,mpow_eq ha.1]
  · rw [conjTranspose_mul,turn_star,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,
        turn_sq hh hu,Matrix.mul_one,v1]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ V Vᴴ,v2,Matrix.mul_one,
        turn_star,turn_sq hh hu]
  · rw [r]
    exact congrArg (rot h) (spec_eq ha.1)

theorem rot_sand (hh : 0 ≤ h) (hu : h ≤ 1) (ha : A.PosDef) (hb : B.PosDef) (t : ℝ) :
    sandTrace (rot h A) (rot h B) t = sandTrace A B t := by
  have hm : sandMat (rot h A) (rot h B) t = rot h (sandMat A B t) := by
    simp only [sandMat,rot_mpow hh hu hb,rot_mul hh hu]
  rw [sandTrace,hm,rot_mpow hh hu (sandMat_posDef ha hb t),rot_trace hh hu]
  rfl

theorem sym_tilt (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    sandTrace (two x y) (tilt x y h) t = sandTrace (tilt x y h) (two x y) t := by
  have hd := two_pos hx hy
  have eq := rot_sand hh hu (rot_pos hh hu hd) hd t
  rw [rot_rot hh hu] at eq
  exact eq

theorem tilt_one (x y : ℝ) : tilt x y 1 = two y x := by
  ext i j : 1
  rw [tilt,turn_star,two,two,realDiag,realDiag,Matrix.mul_apply]
  simp only [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,Fin.sum_univ_two,diagonal_apply]

theorem two_mpow (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    mpow (two x y) p = two (x^p) (y^p) := by
  rw [mpow_of_diag (U := (1 : Sq Bit)) (two_pos hx hy).1 p ![x,y]]
  · simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp
  · simp
  · simp [two]

end QCert

#print axioms QCert.two_pos
#print axioms QCert.two_trace
#print axioms QCert.turn_star
#print axioms QCert.turn_sq
#print axioms QCert.turn_unit
#print axioms QCert.rot
#print axioms QCert.rot_pos
#print axioms QCert.rot_mul
#print axioms QCert.rot_rot
#print axioms QCert.rot_trace
#print axioms QCert.rot_mpow
#print axioms QCert.rot_sand
#print axioms QCert.sym_tilt
#print axioms QCert.tilt_one
#print axioms QCert.two_mpow
