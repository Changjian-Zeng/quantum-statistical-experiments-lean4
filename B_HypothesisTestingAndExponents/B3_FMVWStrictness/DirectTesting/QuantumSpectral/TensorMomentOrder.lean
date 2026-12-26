import QuantumSpectral.TensorMomentInverse

/-! Two-sided norm comparisons using the largest supported inverse eigenvalue
and the largest eigenvalue. No faithfulness is assumed. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M : Space d} {h p c : ℝ}

def forwardScale (G : Space d) := max 1 (opNorm G)

theorem forwardScale_pos (G : Space d) : 0 < forwardScale G :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem moment_power_upper (pg : G.PosSemidef) (hp : 0 ≤ p) :
    matPosRpow G p ≤ (forwardScale G ^ p) • (1 : Space d) := by
  let U : Space d := pg.isHermitian.eigenvectorUnitary
  let ev := pg.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pg.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pg.isHermitian.eigenvectorUnitary
  have hd : G = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pg.isHermitian
  have le := (split_op_le pg (forwardScale_pos G).le).mp (le_max_right _ _)
  have bd := (Matrix.le_iff.mp le).conjTranspose_mul_mul_same U
  generalize e : forwardScale G = cc at bd
  rw [hd,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,hu,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at bd
  subst cc
  rw [matPosRpow_eq_of_unitary_diag pg.isHermitian hu hv ev hd]
  refine moment_diag_upper hv ?_
  intro i
  split
  · next hi =>
    have k := bd.diag_nonneg (i := i)
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
      diagonal_apply_eq,sub_nonneg] at k
    exact Real.rpow_le_rpow hi.le (Complex.le_def.mp k).1 hp
  · exact Real.rpow_nonneg (forwardScale_pos G).le p

theorem tilt_compare (pg : G.PosSemidef) (pm : M.PosSemidef) (s t : ℝ)
    (hc : 0 ≤ c) (cap : matPosRpow G (t-s) ≤ c • (1 : Space d)) :
    opNorm (tilt G M s) ≤ opNorm (tilt G M t) * c := by
  let D := matPosRpow G ((t-s)/2)
  have dh : Dᴴ = D := (isPSD_matPosRpow pg.isHermitian _).1.eq
  have e : D * tilt G M t * D = tilt G M s := by
    unfold tilt D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pg.isHermitian,
      Matrix.mul_assoc _ (matPosRpow G (-t/2)),matPosRpow_mul_matPosRpow pg.isHermitian,
      show (t-s)/2 + -t/2 = -s/2 by ring,show -t/2 + (t-s)/2 = -s/2 by ring]
  have pn := opNorm_nonneg (tilt G M t)
  apply (split_op_le (tilt_psd pg pm s) (mul_nonneg pn hc)).mpr
  have l := (split_op_le (tilt_psd pg pm t) pn).mp le_rfl
  have u := (Matrix.le_iff.mp l).mul_mul_conjTranspose_same D
  rw [dh,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,e,Matrix.smul_mul] at u
  refine (Matrix.le_iff.mpr u).trans ?_
  have ds : D * D = matPosRpow G (t-s) := by
    unfold D
    rw [matPosRpow_mul_matPosRpow pg.isHermitian,add_halves]
  have v := (Matrix.le_iff.mp cap).smul pn
  rw [smul_sub,smul_smul] at v
  rw [ds]
  exact Matrix.le_iff.mpr v

theorem moment_compare_power (pg : G.PosSemidef) (pm : M.PosSemidef)
    {s t : ℝ} (h : s ≤ t) :
    opNorm (tilt G M s) ≤ opNorm (tilt G M t) * forwardScale G ^ (t-s) ∧
    opNorm (tilt G M t) ≤ opNorm (tilt G M s) * supportScale G ^ (t-s) := by
  have lo := sub_nonneg.mpr h
  refine ⟨tilt_compare pg pm s t (Real.rpow_nonneg (forwardScale_pos G).le _)
    (moment_power_upper pg lo),tilt_compare pg pm t s (Real.rpow_nonneg (supportScale_pos G).le _) ?_⟩
  simpa only [neg_sub] using moment_inverse_upper pg lo

end QuantumSpectral

#print axioms QuantumSpectral.forwardScale
#print axioms QuantumSpectral.forwardScale_pos
#print axioms QuantumSpectral.moment_power_upper
#print axioms QuantumSpectral.tilt_compare
#print axioms QuantumSpectral.moment_compare_power
