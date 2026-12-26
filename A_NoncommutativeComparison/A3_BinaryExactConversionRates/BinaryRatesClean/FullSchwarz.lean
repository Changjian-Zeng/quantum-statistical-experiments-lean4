import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert CongruentForms RayForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {D : Type} [Fintype D]

theorem full_trace_cauchy (Z Q : Sq D) :
    ‖(Z * Qᴴ).trace‖ ^ 2 ≤ (Zᴴ * Z).trace.re * (Q * Qᴴ).trace.re := by
  let v (A : Sq D) (i : D × D) := A i.1 i.2
  have pair (A B : Sq D) : star (v B) ⬝ᵥ v A = (A * Bᴴ).trace := by
    rw [dotProduct, Fintype.sum_prod_type, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have sqr (A : Sq D) : (∑ i, ‖v A i‖ ^ 2) = (A * Aᴴ).trace.re := by
    rw [← pair, contact_dot, Complex.ofReal_re]
  have c := dot_cauchy (v Q) (v Z)
  rw [pair, sqr, sqr, mul_comm (Q * Qᴴ).trace.re, Matrix.trace_mul_comm Z Zᴴ] at c
  exact c

theorem full_root_pair (R T Q : Sq D) (hr : Rᴴ = R) :
    (T * (R * Q * R)ᴴ).trace = (R * T * R * Qᴴ).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hr]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ R]
  simp only [Matrix.mul_assoc]

variable [DecidableEq D] {H : Sq D}

theorem full_root_square (h : H.PosDef) (Q : Sq D) :
    let R := CFC.sqrt H
    ((R * Q * R) * (R * Q * R)ᴴ).trace = (Q * H * Qᴴ * H).trace := by
  intro R
  have sq : R * R = H := CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg
  rw [full_root_pair R _ _ (form_root_self H)]
  calc
    _ = (H * (Q * H * Qᴴ)).trace := by
      rw [← sq]
      simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

theorem full_trace_nonneg (h : H.PosDef) (Q : Sq D) :
    0 ≤ (Q * H * Qᴴ * H).trace.re := by
  rw [← full_root_square h Q]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg).1

theorem full_schwarz (h : H.PosDef) (Z Q : Sq D) :
    let T := (CFC.sqrt H)⁻¹ * Z * (CFC.sqrt H)⁻¹
    ‖(Z * Qᴴ).trace‖ ^ 2 ≤ (Tᴴ * T).trace.re * (Q * H * Qᴴ * H).trace.re := by
  intro T
  let R := CFC.sqrt H
  have r : R * R⁻¹ = 1 := form_root_mul_inv h
  have l : R⁻¹ * R = 1 := mul_eq_one_comm.mp r
  have sandwich : R * T * R = Z := by
    change R * (R⁻¹ * Z * R⁻¹) * R = Z
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, r, Matrix.one_mul,
      Matrix.mul_assoc, l, Matrix.mul_one]
  have c := full_trace_cauchy T (R * Q * R)
  rw [full_root_pair R T Q (form_root_self H), sandwich, full_root_square h Q] at c
  exact c

end TargetForms

#print axioms TargetForms.full_trace_cauchy
#print axioms TargetForms.full_root_pair
#print axioms TargetForms.full_root_square
#print axioms TargetForms.full_trace_nonneg
#print axioms TargetForms.full_schwarz
