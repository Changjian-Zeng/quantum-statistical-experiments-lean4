import Blocks

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix Unitary
open scoped ComplexOrder
namespace QCert

variable {I : Type} [Fintype I] [DecidableEq I] {A : Sq I}

omit [Fintype I] in
theorem realDiag_pos {d : I → ℝ} (h : ∀ i, 0 < d i) :
    (realDiag d).PosDef :=
  posDef_diagonal_iff.mpr fun i => Complex.pos_iff.mpr ⟨h i,rfl⟩

theorem realDiag_mul (d e : I → ℝ) :
    realDiag d * realDiag e = realDiag (fun i => d i * e i) := by
  simp only [realDiag,diagonal_mul_diagonal,Complex.ofReal_mul]

theorem mpow_diag {d : I → ℝ} (h : ∀ i, 0 < d i) (p : ℝ) :
    mpow (realDiag d) p = realDiag (fun i => d i ^ p) := by
  have e := mpow_of_diag (U := (1 : Sq I)) (realDiag_pos h).1 p d
    (by simp) (by simp) (by simp)
  simpa using e

theorem mpow_add (hr : A.PosDef) (p q : ℝ) : mpow A (p+q) = mpow A p * mpow A q := by
  let W : Sq I := hr.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self hr.1.eigenvectorUnitary
  let d := hr.1.eigenvalues
  have he (i : I) : d i ^ (p+q) = d i ^ p * d i ^ q :=
    Real.rpow_add (hr.eigenvalues_pos i) p q
  rw [mpow_eq hr.1 (p+q),mpow_eq hr.1 p,mpow_eq hr.1 q]
  change W * realDiag (fun i => d i ^ (p+q)) * Wᴴ =
    W * realDiag (fun i => d i ^ p) * Wᴴ * (W * realDiag (fun i => d i ^ q) * Wᴴ)
  rw [funext he, ← realDiag_mul (fun i => d i ^ p) (fun i => d i ^ q)]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ W, hw, Matrix.mul_one]

theorem mpow_mpow (hr : A.PosDef) (p q : ℝ) :
    mpow (mpow A p) q = mpow A (p*q) := by
  let W : Sq I := hr.1.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := coe_star_mul_self hr.1.eigenvectorUnitary
  have hw' : W * Wᴴ = 1 := coe_mul_star_self hr.1.eigenvectorUnitary
  have he (i : I) : hr.1.eigenvalues i ^ (p*q) = (hr.1.eigenvalues i ^ p)^q :=
    Real.rpow_mul (hr.eigenvalues_pos i).le p q
  rw [mpow_of_diag (mpow_posDef hr p).1 q _ hw hw' (mpow_eq hr.1 p),
    mpow_eq hr.1 (p*q),funext he]

theorem mpow_one (hr : A.PosDef) : mpow A 1 = A := by
  rw [mpow_eq hr.1]
  simpa only [Real.rpow_one] using (spec_eq hr.1).symm

theorem sandTrace_self (hr : A.PosDef) {t : ℝ} (ht : 0 < t) :
    sandTrace A A t = trace A := by
  let p := (1-t)/(2*t)
  have he : sandMat A A t = mpow A (p+1+p) := by
    rw [mpow_add hr, mpow_add hr, mpow_one hr]
    rfl
  unfold sandTrace
  rw [he, mpow_mpow hr, show (p+1+p)*t = 1 from sand_power ht, mpow_one hr]

end QCert
#print axioms QCert.realDiag_pos
#print axioms QCert.realDiag_mul
#print axioms QCert.mpow_diag
#print axioms QCert.mpow_add
#print axioms QCert.mpow_mpow
#print axioms QCert.mpow_one
#print axioms QCert.sandTrace_self
