import QuantumSpectral.TensorMoment

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d m n : ℕ}

variable {G M : Space d}

theorem moment_exp_scale (pg : G.PosSemidef) (r p : ℝ) :
    matPosRpow (Real.exp r • G) p = Real.exp (p*r) • matPosRpow G p := by
  let U : Space d := pg.isHermitian.eigenvectorUnitary
  let v := pg.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := pg.isHermitian.eigenvectorUnitary.property.1
  have uh : U * Uᴴ = 1 := pg.isHermitian.eigenvectorUnitary.property.2
  have hd : G = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := isHermitian_spectral_eq pg.isHermitian
  let w := fun i => Real.exp r * v i
  have ds : Real.exp r • G = U * diagonal (fun i => (w i : ℂ)) * Uᴴ := by
    have e : (fun i => (w i : ℂ)) = Real.exp r • (fun i => (v i : ℂ)) := by
      funext i
      simp only [w,Complex.ofReal_mul,Pi.smul_apply,Complex.real_smul]
    rw [e,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,← hd]
  have es : (fun i => ((if 0 < w i then w i ^ p else 0 : ℝ) : ℂ)) =
      Real.exp (p*r) • (fun i => ((if 0 < v i then v i ^ p else 0 : ℝ) : ℂ)) := by
    funext i
    have n : 0 ≤ v i := pg.eigenvalues_nonneg i
    rcases n.eq_or_lt with z|z
    · simp [w,← z]
    have l : 0 < w i := mul_pos (Real.exp_pos _) z
    simp only [l,z,↓reduceIte,Pi.smul_apply,Complex.real_smul]
    unfold w
    rw [Real.mul_rpow (Real.exp_pos r).le z.le,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,mul_comm r p,Complex.ofReal_mul]
  rw [matPosRpow_eq_of_unitary_diag (pg.smul (Real.exp_pos r).le).isHermitian hu uh w ds,
    matPosRpow_eq_of_unitary_diag pg.isHermitian hu uh v hd,es,diagonal_smul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem tilt_exp_scale (pg : G.PosSemidef) (M : Space d) (a r h : ℝ) :
    tilt (Real.exp r • G) (Real.exp a • M) h = Real.exp (a-h*r) • tilt G M h := by
  unfold tilt
  simp only [moment_exp_scale pg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Real.exp_add]
  congr 2
  ring

theorem moment_support_scale (pg : G.PosSemidef) (M : Space d) (a r : ℝ) :
    matPosRpow G 0 * M = M ↔
    matPosRpow (Real.exp r • G) 0 * (Real.exp a • M) = Real.exp a • M := by
  rw [moment_exp_scale pg,zero_mul,Real.exp_zero,one_smul,Matrix.mul_smul]
  exact (smul_right_injective _ (Real.exp_pos a).ne').eq_iff.symm

theorem tilt_ne_zero (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (h : ℝ) : tilt G M h ≠ 0 := by
  have r : M * matPosRpow G 0 = M := by
    simpa only [conjTranspose_mul,(isPSD_matPosRpow pg.isHermitian 0).1.eq,
      hm.1.isHermitian.eq] using congrArg Matrix.conjTranspose sup
  intro off
  have e := congrArg (fun Z => matPosRpow G (h/2) * Z * matPosRpow G (h/2)) off
  dsimp only [tilt] at e
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    matPosRpow_mul_matPosRpow pg.isHermitian,Matrix.mul_assoc _ (matPosRpow G (-h/2)),
    matPosRpow_mul_matPosRpow pg.isHermitian,show h/2 + -h/2 = 0 by ring,
    show -h/2 + h/2 = 0 by ring,sup,r,Matrix.mul_zero,Matrix.zero_mul] at e
  exact one_ne_zero (hm.2.symm.trans ((congrArg Matrix.trace e).trans (Matrix.trace_zero _ _)))

theorem power_trace_pos (pg : G.PosSemidef) (ng : G ≠ 0) (p : ℝ) :
    0 < (matPosRpow G p).trace.re := by
  have pn : (matPosRpow G p).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (matPosRpow G (p/2))
    rwa [(isPSD_matPosRpow pg.isHermitian _).1.eq,
      matPosRpow_mul_matPosRpow pg.isHermitian,add_halves] at h
  have t := Complex.nonneg_iff.mp pn.trace_nonneg
  refine t.1.lt_of_ne (fun e => ng ?_)
  have zero := pn.trace_eq_zero_iff.mp (Complex.ext e.symm t.2.symm)
  have h := matPosRpow_mul_matPosRpow pg.isHermitian p (1-p)
  rw [zero,Matrix.zero_mul,show p + (1-p) = 1 by ring,matPosRpow_one_eq_self (moment_isPSD pg)] at h
  exact h.symm

theorem tilt_moment_pos (pg : G.PosSemidef) (hm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (h : ℝ) {p : ℝ} (_hp : 0 < p) :
    0 < (matPosRpow (tilt G M h) p).trace.re :=
  power_trace_pos (tilt_psd pg hm.1 h) (tilt_ne_zero pg hm sup h) p

end QuantumSpectral

#print axioms QuantumSpectral.moment_exp_scale
#print axioms QuantumSpectral.tilt_exp_scale
#print axioms QuantumSpectral.moment_support_scale
#print axioms QuantumSpectral.tilt_ne_zero
#print axioms QuantumSpectral.power_trace_pos
#print axioms QuantumSpectral.tilt_moment_pos
