import ZeroInterDuality.SymmetricCompression
import DecisionChannel

noncomputable section
namespace MultipleDecisions
open Matrix Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

def squarePower (P Q : Mat (Fin d)) (s : ℝ) :=
  ((matPosRpow P (s/2) * matPosRpow Q ((1-s)/2)) ^ 2).trace.re

theorem spectral_positive {P : Mat (Fin d)} (hp : P.PosSemidef) : IsPSD P := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [hB]
  exact isPSD_conjTranspose_mul B

theorem fourth_trace (M : Mat (Fin d)) :
    schattenNormPow M 4 = ((M * Mᴴ)^2).trace.re := by
  let H := M * Mᴴ
  have h : IsPSD H := isPSD_mul_conjTranspose M
  let U := h.1.eigenvectorUnitary.val
  let x := h.1.eigenvalues
  let D : Mat (Fin d) := diagonal fun i => (x i : ℂ)
  have hu : Uᴴ * U = 1 := h.1.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.1.eigenvectorUnitary.property.2
  have he : M * Mᴴ = U * D * Uᴴ := isHermitian_spectral_eq h.1
  rw [schattenNormPow_eq_of_unitary_diag M hu hv x (fun i => h.eigenvalues_nonneg i) he,
    he,sq,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,hu,
    Matrix.one_mul]
  simp only [D,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,diagonal_apply_eq,
    Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re,show (4:ℝ)/2 = 2 by norm_num,
    Real.rpow_two,sq]

theorem cyclic_square (A B : Mat (Fin d)) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (((A*B) * (A*B)ᴴ)^2).trace = (((A*A) * (B*B))^2).trace := by
  rw [conjTranspose_mul,ha.eq,hb.eq,sq,sq]
  calc
    _ = (A * (B * B * A * A * B * B) * A).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]

theorem square_as_fourth {P Q : Mat (Fin d)} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (s : ℝ) : squarePower P Q s =
      schattenNormPow (matPosRpow P (s/2/2) * matPosRpow Q ((1-s)/2/2)) 4 := by
  rw [fourth_trace,cyclic_square _ _ (isPSD_matPosRpow hp _).1 (isPSD_matPosRpow hq _).1,
    matPosRpow_mul_matPosRpow hp,matPosRpow_mul_matPosRpow hq,
    add_halves,add_halves]
  rfl

theorem square_compression {S : Set (Mat (Fin d))} (C : StarSubalgCompression S)
    {P Q : Mat (Fin d)} (hP : P ∈ S) (hQ : Q ∈ S) (hp : IsPSD P) (hq : IsPSD Q)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    squarePower (C.compress.apply P) (C.compress.apply Q) s = squarePower P Q s := by
  rw [square_as_fourth (C.compress.map_psd hp).1 (C.compress.map_psd hq).1,
    square_as_fourth hp.1 hq.1]
  have e := C.preserve_schatten hP hQ hp hq (u := s/2) (v := (1-s)/2)
    (by linarith) (by linarith) (by linarith)
  rw [show 2/(s/2+(1-s)/2) = 4 by
    rw [show s/2+(1-s)/2 = 1/2 by ring]; norm_num] at e
  exact e

end MultipleDecisions
