import QuantumSpectral.TensorMomentBasic

/-! Functional calculus respects intertwiners even for different kernel
dimensions. In particular, powers of the two Gram matrices have equal trace. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {A B X : Space d}

private theorem diag_iff {U V : Space d} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (D E : Space d) :
    U * D * Uᴴ * X = X * (V * E * Vᴴ) ↔ D * (Uᴴ * X * V) = (Uᴴ * X * V) * E := by
  constructor
  · intro h
    have t := congrArg (fun Z => Uᴴ * Z * V) h
    simp only [Matrix.mul_assoc,hv,Matrix.mul_one] at t ⊢
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul] at t
    exact t
  · intro h
    have t := congrArg (fun Z => U * Z * Vᴴ) h
    simp only [Matrix.mul_assoc,mul_eq_one_comm.mp hv,Matrix.mul_one] at t ⊢
    rw [← Matrix.mul_assoc U Uᴴ,mul_eq_one_comm.mp hu,Matrix.one_mul] at t
    exact t

theorem meet_pair_intertwine (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hx : A * X = X * B) (p : ℝ) : matPosRpow A p * X = X * matPosRpow B p := by
  let U : Space d := ha.eigenvectorUnitary
  let V : Space d := hb.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul ha.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := unitary_conjTranspose_mul hb.eigenvectorUnitary
  have da : A = U * diagonal (fun i => (ha.eigenvalues i : ℂ)) * Uᴴ := isHermitian_spectral_eq ha
  have db : B = V * diagonal (fun i => (hb.eigenvalues i : ℂ)) * Vᴴ := isHermitian_spectral_eq hb
  rw [matPosRpow_eq_of_unitary_diag ha hu (mul_eq_one_comm.mp hu) ha.eigenvalues da,
    matPosRpow_eq_of_unitary_diag hb hv (mul_eq_one_comm.mp hv) hb.eigenvalues db,
    diag_iff hu hv]
  rw [da,db,diag_iff hu hv] at hx
  ext i j
  have e := congrArg (fun Z : Space d => Z i j) hx
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e ⊢
  by_cases zero : (Uᴴ * X * V) i j = 0
  · simp [zero]
  rw [mul_comm _ (↑(hb.eigenvalues j) : ℂ)] at e
  have eq := Complex.ofReal_injective (mul_right_cancel₀ zero e)
  rw [eq,mul_comm]

theorem meet_pair_trace_swap (X : Space d) (p : ℝ) :
    (matPosRpow (X * Xᴴ) p).trace = (matPosRpow (Xᴴ * X) p).trace := by
  have ha := isPSD_mul_conjTranspose X
  have hb := isPSD_conjTranspose_mul X
  have eq := meet_pair_intertwine ha.1 hb.1 (Matrix.mul_assoc X Xᴴ X) (p-1)
  have one (A : Space d) (pa : IsPSD A) :
      matPosRpow A (p-1) * A = matPosRpow A p := by
    calc
      _ = matPosRpow A (p-1) * matPosRpow A 1 := by rw [matPosRpow_one_eq_self pa]
      _ = _ := by rw [matPosRpow_mul_matPosRpow pa.1,sub_add_cancel]
  rw [← one _ ha,← Matrix.mul_assoc,eq,Matrix.mul_assoc,Matrix.trace_mul_comm X,Matrix.mul_assoc,one _ hb]

end QuantumSpectral

#print axioms QuantumSpectral.meet_pair_intertwine
#print axioms QuantumSpectral.meet_pair_trace_swap
