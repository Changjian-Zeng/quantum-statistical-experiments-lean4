import FoldedPowers

noncomputable section
namespace MultipleDecisions
open Matrix Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

open BlockDiagMemory

def firstPower (P Q : Mat (Fin d)) (s : ℝ) :=
  (matPosRpow P s * matPosRpow Q (1-s)).trace.re

theorem second_trace (M : Mat (Fin d)) :
    schattenNormPow M 2 = (M * Mᴴ).trace.re := by
  have h := isPSD_mul_conjTranspose M
  let U := h.1.eigenvectorUnitary.val
  let x := h.1.eigenvalues
  let D : Mat (Fin d) := diagonal fun i => (x i : ℂ)
  have hu : Uᴴ * U = 1 := h.1.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.1.eigenvectorUnitary.property.2
  have he : M * Mᴴ = U * D * Uᴴ := isHermitian_spectral_eq h.1
  rw [schattenNormPow_eq_of_unitary_diag M hu hv x (fun i => h.eigenvalues_nonneg i) he,
    he,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
  simp [D,Complex.re_sum]

theorem first_as_second {P Q : Mat (Fin d)} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (s : ℝ) : firstPower P Q s =
      schattenNormPow (matPosRpow P (s/2) * matPosRpow Q ((1-s)/2)) 2 := by
  have h (A B : Mat (Fin d)) (ha : A.IsHermitian) (hb : B.IsHermitian) :
      ((A*B) * (A*B)ᴴ).trace = ((A*A)*(B*B)).trace := by
    rw [conjTranspose_mul,ha.eq,hb.eq]
    calc
      _ = (A * (B*B) * A).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle]
  rw [second_trace,h _ _ (isPSD_matPosRpow hp _).1 (isPSD_matPosRpow hq _).1,
    matPosRpow_mul_matPosRpow hp,matPosRpow_mul_matPosRpow hq,add_halves,add_halves]
  rfl

theorem first_tensor {P Q : Mat (Fin d)} (hp : IsPSD P) (hq : IsPSD Q)
    (n : ℕ) (s : ℝ) :
    firstPower (matTensorPow P n) (matTensorPow Q n) s = (firstPower P Q s)^n := by
  induction n with
  | zero =>
    rw [matTensorPow,matTensorPow,pow_zero,firstPower,positive_power_unit,positive_power_unit]
    simp
  | succ n ih =>
    have ha := tensor_positive hp n
    have hb := tensor_positive hq n
    rw [pow_succ (firstPower P Q s),← ih,first_as_second (tensor_positive hp (n+1)).1
      (tensor_positive hq (n+1)).1,first_as_second ha.1 hb.1,first_as_second hp.1 hq.1,
      matTensorPow,matTensorPow]
    erw [matPosRpow_matTensor ha hp,matPosRpow_matTensor hb hq,matTensor_mul,
      schattenNormPow_matTensor]

theorem first_compression {S : Set (Mat (Fin d))} (C : StarSubalgCompression S)
    {P Q : Mat (Fin d)} (hP : P ∈ S) (hQ : Q ∈ S) (hp : IsPSD P) (hq : IsPSD Q)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    firstPower (C.compress.apply P) (C.compress.apply Q) s = firstPower P Q s := by
  rw [first_as_second (C.compress.map_psd hp).1 (C.compress.map_psd hq).1,
    first_as_second hp.1 hq.1]
  have e := C.preserve_schatten hP hQ hp hq (u := s) (v := 1-s)
    hs (by linarith) (by linarith)
  rw [show s+(1-s) = 1 by ring,div_one] at e
  exact e

theorem folded_both_closed (hd : 0 < d) (n : ℕ) :
    ∃ C : WordFold d n, ∀ P Q : Mat (Fin d), P.PosSemidef → Q.PosSemidef →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        squarePower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (squarePower P Q s)^n ∧
        firstPower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (firstPower P Q s)^n := by
  obtain ⟨B,hB⟩ := exists_symmetric_tensorPow_compression d n hd
  let e := (tupleEquivPow d n).symm
  let f := Equiv.refl (Fin B.D)
  obtain ⟨L,hL⟩ := relabel_cptp B.compress e f
  obtain ⟨R,hR⟩ := relabel_cptp B.recover f e
  have he (X : Mat (Fin d)) :
      tensorPowerMat X n = (matTensorPow X n).submatrix e e := by
    ext a b
    exact (matTensorPow_apply_tuple X n a b).symm
  have hi (X : Mat (Fin d)) : R.apply (L.apply (tensorPowerMat X n)) = tensorPowerMat X n := by
    rw [he,hL,hR,B.round_trip _ (matTensorPow_mem_symSubalg X n)]
  refine ⟨⟨B.D,B.hD_pos,hB,L,R,hi⟩,fun P Q hp hq s hs ht => ?_⟩
  have hl (X : Mat (Fin d)) :
      L.apply (tensorPowerMat X n) = B.compress.apply (matTensorPow X n) := by
    rw [he,hL]
    rfl
  change squarePower (L.apply (tensorPowerMat P n)) (L.apply (tensorPowerMat Q n)) s = _ ∧
    firstPower (L.apply (tensorPowerMat P n)) (L.apply (tensorPowerMat Q n)) s = _
  rw [hl,hl]
  refine ⟨square_fold_tensor B hp hq hs ht,?_⟩
  have hP := spectral_positive hp
  have hQ := spectral_positive hq
  rw [first_compression B (matTensorPow_mem_symSubalg _ _) (matTensorPow_mem_symSubalg _ _)
    (tensor_positive hP n) (tensor_positive hQ n) hs ht,first_tensor hP hQ]

theorem folded_both_exists (hd : 0 < d) (n : ℕ) :
    ∃ C : WordFold d n, ∀ P Q : Mat (Fin d), P.PosDef → Q.PosDef →
      ∀ s : ℝ, 0 < s → s < 1 →
        squarePower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (squarePower P Q s)^n ∧
        firstPower (C.forward.apply (tensorPowerMat P n)) (C.forward.apply (tensorPowerMat Q n)) s =
          (firstPower P Q s)^n := by
  obtain ⟨C,h⟩ := folded_both_closed hd n
  exact ⟨C,fun P Q hp hq s hs ht => h P Q hp.posSemidef hq.posSemidef s hs.le ht.le⟩

end MultipleDecisions
