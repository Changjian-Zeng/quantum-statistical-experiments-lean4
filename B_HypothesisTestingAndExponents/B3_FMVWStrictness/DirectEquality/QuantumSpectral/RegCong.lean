import QuantumSpectral.RegCongGram

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


theorem reg_sum_positive (px : X.PosDef) (py : Y.PosSemidef) (h : ℝ) :
    relativeArc X Y h = matPosRpow (X+Y) (1/2) * (matPosRpow (tilt (X+Y) X 1) (1-h) *
      matPosRpow (tilt (X+Y) Y 1) h) * matPosRpow (X+Y) (1/2) := by
  let S := X+Y
  have ps : S.PosDef := px.add_posSemidef py
  let A := matPosRpow X (1/2)
  let U := matPosRpow S (-1/2)
  let V := matPosRpow S (1/2)
  let B := U*A
  let K := tilt X Y 1
  let D := tilt S X 1
  let E := tilt S Y 1
  have hk : K.PosSemidef := tilt_psd px.posSemidef py 1
  have a : Aᴴ=A := (isPSD_matPosRpow px.isHermitian _).1.eq
  have u : Uᴴ=U := (isPSD_matPosRpow ps.isHermitian _).1.eq
  have vu : V*U=1 := by
    unfold U V
    rw [neg_div, reg_prod ps]
  have uv : U*V=1 := mul_eq_one_comm.mp vu
  have d : D = B * Bᴴ := by
    unfold B
    rw [conjTranspose_mul,a,u,← Matrix.mul_assoc,Matrix.mul_assoc U]
    have e : A * A = X := by
      unfold A
      rw [matPosRpow_mul_matPosRpow px.isHermitian,add_halves,
        matPosRpow_one_eq_self (moment_isPSD px.posSemidef)]
    rw [e]
    rfl
  have y : E = B*K*Bᴴ := by
    have c : matPosRpow X 0 * Y = Y := by
      have q := reg_prod px 0
      rw [matPosRpow_mul_matPosRpow px.isHermitian, add_neg_cancel] at q
      rw [q,Matrix.one_mul]
    have k : A*K*A = Y := supported_recover px.posSemidef py c _
    unfold B
    rw [conjTranspose_mul,a,u,← Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.mul_assoc U,k]
    rfl
  have l : D + E = 1 := by
    unfold D E tilt
    rw [← Matrix.add_mul,← Matrix.mul_add,show X+Y = S from rfl]
    change U * S * U = 1
    have e : V * V = S := by
      unfold V
      rw [matPosRpow_mul_matPosRpow ps.isHermitian,add_halves,
        matPosRpow_one_eq_self (moment_isPSD ps.posSemidef)]
    rw [← e,← Matrix.mul_assoc U,uv,Matrix.one_mul,vu]
  have f := reg_power_gram hk d y l h
  change A * matPosRpow K h * Aᴴ = V * (matPosRpow D (1-h) * matPosRpow E h) * V
  rw [← f]
  unfold B
  rw [conjTranspose_mul,u,Matrix.mul_assoc V,Matrix.mul_assoc _ (Aᴴ * U),Matrix.mul_assoc Aᴴ,uv,
    Matrix.mul_one,← Matrix.mul_assoc V,← Matrix.mul_assoc V,← Matrix.mul_assoc V,vu,Matrix.one_mul]

theorem reg_sum_formula (px : X.PosDef) (py : Y.PosDef) (h : ℝ) :
    relativeArc X Y h = matPosRpow (X+Y) (1/2) * (matPosRpow (tilt (X+Y) X 1) (1-h) *
      matPosRpow (tilt (X+Y) Y 1) h) * matPosRpow (X+Y) (1/2) :=
  reg_sum_positive px py.posSemidef h

end QuantumSpectral
#print axioms QuantumSpectral.reg_sum_positive
#print axioms QuantumSpectral.reg_sum_formula

