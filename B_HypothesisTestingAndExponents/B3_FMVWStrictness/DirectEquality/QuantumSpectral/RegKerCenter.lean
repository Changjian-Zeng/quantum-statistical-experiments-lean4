import QuantumSpectral.RegKerBasics

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

theorem reg_tilt_self (ps : S.PosSemidef) : tilt S S 1 = supportProj S := by
  conv_lhs =>
    unfold tilt
    lhs
    rhs
    rw [← matPosRpow_one_eq_self (moment_isPSD ps)]
  rw [matPosRpow_mul_matPosRpow ps.isHermitian,matPosRpow_mul_matPosRpow ps.isHermitian,
    show (-1:ℝ)/2 + 1 + -1/2 = 0 by ring]
  rfl

theorem reg_tilt_center {A : Space d} (pa : A.PosSemidef) {M : Space d}
    (c : ℝ) (m : X - c • S = M - c • A) :
    tilt A M 1 = tilt A (X - c • S) 1 + c • supportProj A := by
  rw [m,← reg_tilt_self pa]
  simp only [tilt,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,sub_add_cancel]

theorem reg_tilt_center_restrict (px : X.PosSemidef) (ps : S.PosSemidef)
    (le : X ≤ S) {A : Space d} (pa : A.PosSemidef) (c : ℝ) :
    let R := matPosRpow A (-1/2) * supportProj S
    tilt A (X - c • S) 1 = R * (X - c • S) * Rᴴ := by
  have s : supportProj S * X = X := split_trace_support ps px le
  have t : supportProj S * S = S := supportProj_mul_self_psd (moment_isPSD ps)
  have b : X * supportProj S = X := by
    simpa only [conjTranspose_mul,px.isHermitian.eq,(supportProj_isHermitian ps.isHermitian).eq]
      using congrArg Matrix.conjTranspose s
  have u : S * supportProj S = S := by
    simpa only [conjTranspose_mul,ps.isHermitian.eq,(supportProj_isHermitian ps.isHermitian).eq]
      using congrArg Matrix.conjTranspose t
  have a : supportProj S * (X - c • S) = X - c • S := by rw [Matrix.mul_sub,Matrix.mul_smul,s,t]
  have d : (X - c • S) * supportProj S = X - c • S := by rw [Matrix.sub_mul,Matrix.smul_mul,b,u]
  dsimp only
  rw [conjTranspose_mul,(supportProj_isHermitian ps.isHermitian).eq,
    (isPSD_matPosRpow pa.isHermitian _).1.eq,Matrix.mul_assoc _ (supportProj S),a,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (X - c • S),d]
  rfl

theorem reg_tilt_shift (px : X.PosSemidef) (ps : S.PosSemidef) (le : X ≤ S) (c : ℝ)
    {t : ℝ} (p : 0 < t) :
    let R := matPosRpow (S+t • 1) (-1/2) * supportProj S
    tilt (S+t • 1) (X+(c*t) • 1) 1 = R * (X-c • S) * Rᴴ + c • (1 : Space d) := by
  have pd : (S+t • 1).PosDef := Matrix.PosDef.posSemidef_add ps (Matrix.PosDef.one.smul p)
  have f : supportProj (S+t • 1) = 1 :=
    pd.isUnit.mul_right_cancel (by rw [Matrix.one_mul]; exact supportProj_mul_self_psd (moment_isPSD pd.posSemidef))
  have m : X - c • S = X+(c*t) • (1 : Space d) - c • (S+t • 1) := by
    rw [smul_add,smul_smul]
    abel
  rw [reg_tilt_center pd.posSemidef c m,f,reg_tilt_center_restrict px ps le pd.posSemidef]

end QuantumSpectral

#print axioms QuantumSpectral.reg_tilt_self
#print axioms QuantumSpectral.reg_tilt_center
#print axioms QuantumSpectral.reg_tilt_center_restrict
#print axioms QuantumSpectral.reg_tilt_shift
